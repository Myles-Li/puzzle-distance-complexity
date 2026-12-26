-- SPDX-License-Identifier: MIT
-- 空格从道路编号 m 走至 d。计入所有源格以免把中途空格错误地当作数字。
import PayerRoad
open ClearRows
namespace Geo.Comb
open Nest
def region (n k h : Nat) (v : XY) := zone k h (localAt n v)

namespace Road
variable {n k h m d i : Nat} {e : Int} {v : XY} (r : Road n k h e)

def spot (i : Nat) := actual n (r.path.point i)
def endIdx := r.path.count-1

theorem last_bound : r.endIdx<r.path.count := by
  have := r.path.positive
  unfold endIdx
  omega

theorem start : r.spot 0=(e,1) := by simp [spot,r.path.start,actual];omega
theorem last : r.spot r.endIdx=((n:Int),(n:Int)) := by simp [spot,endIdx,r.path.stop,actual]

theorem edge (hi : i+1<r.path.count) : Adj (r.spot (i+1)) (r.spot i) :=
  actual_adj (r.path.link _ hi)

theorem simple (hi : i<r.path.count) (hm : m<r.path.count) (eq : r.spot i=r.spot m) : i=m :=
  r.path.simple i m hi hm (actual_inj eq)

theorem outside (hi : i<r.path.count) : ¬region n k h (r.spot i) := by
  simp only [region,spot,local_actual]
  exact r.off _ ⟨i,hi,rfl⟩

theorem access {j : Nat} (hj : j≤h) (hi : i<k) :
    ∃ d, d<r.endIdx ∧ r.spot d=actual n (floor j i) := by
  obtain ⟨d,hd,eq⟩ := r.reaches _ hj _ hi
  have diff : d≠r.endIdx := by
    intro same
    rw [same,endIdx,r.path.stop] at eq
    simp only [floor,Prod.mk.injEq] at eq
    omega
  refine ⟨d,by unfold endIdx at *;omega,?_⟩
  rw [spot,eq]

def run (d : Nat) : Nat → Flow
  | 0 => unit
  | m+1 => if m<d then unit else compose (line (r.spot (m+1)) (r.spot m)) (run d m)

theorem self (d : Nat) : r.run d d=unit := by
  cases d with
  | zero => rfl
  | succ d => rw [run,if_pos (by omega)]

theorem travel (order : d≤m) (hm : m<r.path.count) :
    Sound n (r.spot m) (r.spot d) (r.run d m) := by
  induction m with
  | zero =>
    rw [show d=0 by omega,r.self]
    exact sound_unit _ _
  | succ m ih =>
    by_cases eq : d=m+1
    · rw [eq,r.self]
      exact sound_unit _ _
    rw [run,if_neg (by omega)]
    apply Sound.join (b:=r.spot m)
    · exact sound_step (r.fits _ ⟨m,by omega,rfl⟩) (r.edge hm)
    exact ih (by omega) (by omega)

theorem unchanged (order : d≤m) (hm : m<r.path.count)
    (miss : ∀ i, d≤i → i<m → v≠r.spot i) : r.run d m v=⟨v,0⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    by_cases eq : d=m+1
    · rw [eq,r.self];rfl
    rw [run,if_neg (by omega),compose,line_adj (r.edge hm),if_neg (miss _ (by omega) (by omega))]
    simp [ih (by omega) (by omega) (fun j a b => miss j a (by omega))]

theorem changed (hd : d≤i) (hi : i<m) (hm : m<r.path.count) :
    r.run d m (r.spot i)=⟨r.spot (i+1),1⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [run,if_neg (by omega),compose,line_adj (r.edge hm)]
    by_cases eq : i=m
    · subst i
      rw [if_pos rfl]
      have rest := r.unchanged (v:=r.spot (m+1)) hd (by omega : m<r.path.count)
        (fun j _ hj e => by have := r.simple hm (by omega) e;omega)
      simp [rest]
    have diff : r.spot i≠r.spot m := fun e => eq (r.simple (by omega) (by omega) e)
    rw [if_neg diff]
    simp [ih (by omega) (by omega)]

theorem slice (order : d≤m) (hm : m<r.path.count) (v : XY) :
    r.run d m v=⟨v,0⟩ ∨ ∃ i, d≤i ∧ i<m ∧ v=r.spot i ∧ r.run d m v=⟨r.spot (i+1),1⟩ := by
  by_cases hit : ∃ i, d≤i ∧ i<m ∧ v=r.spot i
  · obtain ⟨i,a,b,rfl⟩ := hit
    exact .inr ⟨_,a,b,rfl,r.changed a b hm⟩
  exact .inl (r.unchanged order hm (fun i a b eq => hit ⟨_,a,b,eq⟩))

theorem vacant (hd : d<m) (hm : m<r.path.count) (v : XY) : (r.run d m v).pos≠r.spot d := by
  rcases r.slice (Nat.le_of_lt hd) hm v with idle|⟨i,a,b,rfl,shift⟩
  · rw [idle]
    intro eq
    change v=r.spot d at eq
    rw [eq,r.changed (Nat.le_refl _) hd hm] at idle
    exact Nat.noConfusion (congrArg Token.cost idle)
  rw [shift]
  intro eq
  have := r.simple (by omega : i+1<r.path.count) (by omega : d<r.path.count) eq
  omega

theorem rest (order : d≤m) (hm : m<r.path.count) (inside : region n k h v) :
    r.run d m v=⟨v,0⟩ := by
  apply r.unchanged order hm
  intro i _ hi eq
  exact r.outside (by omega : i<r.path.count) (eq ▸ inside)

theorem exterior (order : d≤m) (hm : m<r.path.count) (out : ¬region n k h v) :
    ¬region n k h (r.run d m v).pos := by
  rcases r.slice order hm v with eq|⟨i,_,_,_,eq⟩
  · rw [eq]
    exact out
  rw [eq]
  exact r.outside (by omega : i+1<r.path.count)

theorem split_run (order : d≤m) :
    compose (r.run d m) (r.run 0 d)=r.run 0 m := by
  induction m with
  | zero =>
    rw [show d=0 by omega,r.self]
    funext v
    exact idle_before rfl
  | succ m ih =>
    by_cases eq : d=m+1
    · rw [eq,r.self]
      funext v
      exact idle_before rfl
    rw [run,if_neg (by omega),compose_assoc,ih (by omega)]
    conv => rhs; rw [run,if_neg (by omega)]

def base := r.run 0 r.endIdx

theorem base_idle (inside : region n k h v) : r.base v=⟨v,0⟩ :=
  r.rest (Nat.zero_le _) r.last_bound inside

theorem base_metric (v : XY) :
    (r.base v).cost=md v (r.base v).pos ∧
    ((r.base v).pos=v ∨ (e≤v.1 ∧ e<(r.base v).pos.1)) := by
  unfold base
  rcases r.slice (Nat.zero_le _) r.last_bound v with idle|⟨i,_,hi,rfl,shift⟩
  · simp [idle,md]
  rw [shift]
  have bound := r.last_bound
  have hi' : i+1<r.path.count := by omega
  refine ⟨(Payer.step_md (r.edge hi')).symm,.inr ⟨r.low _ ⟨i,by omega,rfl⟩,?_⟩⟩
  have atLeast := r.low _ ⟨i+1,hi',rfl⟩
  have diff : e≠(actual n (r.path.point (i+1))).1 := by
    intro eq
    have ref := r.unique _ ⟨i+1,hi',rfl⟩ eq
    have := r.path.simple _ _ hi' r.path.positive (ref.trans r.path.start.symm)
    omega
  change e<(actual n (r.path.point (i+1))).1
  omega

#print axioms travel
#print axioms slice
#print axioms vacant
#print axioms exterior
#print axioms split_run
#print axioms base_metric

end Road
end Geo.Comb
