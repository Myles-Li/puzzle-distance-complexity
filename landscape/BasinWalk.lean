/-
SPDX-License-Identifier: MIT
把按标签的移动解释成标准滑块盘的真实滑步。
所有选择的第二段都有相同的终盘 S。从 S 逆行并沿第一列向上，
每一步都使关于固定行序目标的曼哈顿和恰降一。
-/
import BasinRoute
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1300000
variable {n m k q b : Nat} {f g t : Flow} {x y : Normal n}

def evalBoard (n m : Nat) (f : Flow) (z : XY) : Normal n :=
  (fun i => (f ((source n m).1 i)).pos,z)

def topClear (n m : Nat) (x : Normal n) :=
  x.2=(1,1) ∧ ∀ i, (x.1 i).1<(m:Int)+1 → x.1 i=(rowGoal n).1 i

def fee (n : Nat) (f : Flow) (x : Normal n) :=
  total ((labels n).map (fun i => (f (x.1 i)).cost))

def stamp (n q b : Nat) (p : Nat → Perm q) (y : Normal n) :=
  ∀ j, b≤j → j<b+q → ∀ i : Fin q, ∀ v, (rowGoal n).1 v=sample q j i →
     y.1 v=stored q j ((p j).to i)

theorem spend {a c : XY} (e : Sound n a c f) (ok : Filled n x) (start : x.2=a) :
    ∃ y : Normal n, Filled n y ∧ y.2=c ∧ (∀ i, y.1 i=(f (x.1 i)).pos) ∧
      Walk (RealEdge n) x (fee n f x) y :=
  e (labels n) (clean_labels n) (complete_labels n) x ok start

theorem score_gain (metric : Metric t) (safe : Protected ((m:Int)+1) t) (eq : compose f g=t)
    (first : ∀ i, x.1 i=(f ((source n m).1 i)).pos)
    (last : ∀ i, y.1 i=(g (x.1 i)).pos) :
    score n y=score n (source n m)+fee n f (source n m)+fee n g x := by
  have one : weight (rowGoal n) y = fun i =>
      weight (rowGoal n) (source n m) i + (f ((source n m).1 i)).cost + (g (x.1 i)).cost := by
    funext i
    have h := spin_metric metric safe ((rowGoal n).1 i)
    rw [←eq] at h
    unfold weight
    rw [last,first,Nat.add_assoc]
    exact h
  rw [score,manhattan,one,total_add,total_add]
  rfl


theorem restore_result (size : 0<n) (safe : Protected ((m:Int)+1) f)
    (first : ∀ i, x.1 i=(f ((source n m).1 i)).pos)
    (last : ∀ i, y.1 i=(restore m (x.1 i)).pos) (endp : y.2=(1,1)) :
    score n x=score n y+fee n (restore m) x ∧ topClear n m y := by
  have unit (i) :
      weight (rowGoal n) x i=weight (rowGoal n) y i + (restore m (x.1 i)).cost ∧
      ((y.1 i).1<(m:Int)+1 → y.1 i=(rowGoal n).1 i) := by
    have inside := (goal_full size).1.labeled i
    unfold weight
    rw [last,first]
    exact restore_effect safe ((rowGoal n).1 i) (by unfold InBoard at inside; omega)
  have one : weight (rowGoal n) x = fun i =>
      weight (rowGoal n) y i + (restore m (x.1 i)).cost := funext (fun i => (unit i).1)
  refine ⟨?_,endp,fun i => (unit i).2⟩
  rw [score,manhattan,one,total_add]
  rfl

theorem read_result {p : Nat → Perm q} (read : Kept p b (b+q) f)
    (same : (m:Int)+1=edge b) (first : ∀ i, x.1 i=(f ((source n m).1 i)).pos)
    (last : ∀ i, y.1 i=(restore m (x.1 i)).pos) : stamp n q b p y := by
  intro j lo hi i v hv
  rw [last,first]
  change (restore m (f (spin m ((rowGoal n).1 v))).pos).pos=_
  rw [hv]
  exact restore_read read same j lo hi i

inductive Falls (n : Nat) (s : Normal n) : Nat → Normal n → Prop where
  | start : Falls n s 0 s
  | move {k : Nat} {x y : Normal n} (path : Falls n s k x)
      (e : RealEdge n x y) (gain : score n x=score n y+1) : Falls n s (k+1) y

theorem Falls.path (descent : Falls n x k y) :
    Walk (RealEdge n) x k y ∧ score n x=score n y+k := by
  induction descent with
  | start => exact ⟨.root,rfl⟩
  | move _ e gain ih => exact ⟨.snoc ih.1 e,by omega⟩

theorem descent (path : Walk (RealEdge n) x k y) (gain : score n x=score n y+k) :
    Falls n x k y := by
  induction path with
  | root => exact .start
  | snoc p e ih =>
    have a := md_walk (clean_labels n) (complete_labels n) p (rowGoal n)
    have b := score_step e
    unfold score at *
    exact .move (ih (by omega)) e (by unfold score; omega)


theorem run {p : Nat → Perm q}
    (large : 5≤n) (fit : m+1≤n) (even : m%2=0) (same : (m:Int)+1=edge b)
    (metric : Metric t) (safe : Protected (edge b) t)
    (up : Sound n (n,n) (edge b,1) f)
    (down : Sound n (edge b,1) (edge (b+q),3) g)
    (left : Protected (edge b) f) (eq : compose f g=t) (read : Kept p b (b+q) f) :
    let S := evalBoard n m t (edge (b+q),3)
    Arrive n (rowGoal n) S ∧ ∃ y, Filled n y ∧ topClear n m y ∧
      stamp n q b p y ∧ ∃ k, Falls n S k y := by
  have ready := source_arrive large fit even
  obtain ⟨x,ok,cut,first,w⟩ := spend up ready.1 (source_blank large)
  obtain ⟨v,good,last,second,z⟩ := spend down ok cut
  have vEq : v=evalBoard n m t (edge (b+q),3) := by
    refine Prod.ext ?_ last
    funext i
    rw [second,first,←eq]
    rfl
  have xEq : x.2=((m:Int)+1,1) := by rw [cut,same]
  obtain ⟨y,valid,endp,returning,exit⟩ := spend (@sound_restore n (by omega) m) ok xEq
  have output := read_result read same first returning
  rw [←same] at safe left
  have price := score_gain metric safe eq first second
  obtain ⟨diff,clear⟩ := restore_result (by omega) left first returning endp
  have lower := md_walk (clean_labels n) (complete_labels n) (reverse_path w) (rowGoal n)
  have upper := md_walk (clean_labels n) (complete_labels n) (reverse_path z) (rowGoal n)
  dsimp only
  rw [←vEq]
  refine ⟨ready.join ⟨good,_,w.join z⟩,y,valid,clear,output,
    fee n g x + fee n (restore m) x,?_⟩
  apply descent ((reverse_path z).join exit)
  unfold score at *
  omega

#print axioms run
end Geo.Basin
