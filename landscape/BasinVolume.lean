/-
SPDX-License-Identifier: MIT
给定左上空格，在严格低于初分加 12p 的区域里放置 p 个标记。
每两行独立选 p 个方格中的一个。下界控制整条路线，并且只数不同的终盘。
-/
import BasinStamp
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
variable {n k h p t j i R : Nat} {x y : Normal n}

def Inside (n R : Nat) (x y : Normal n) := ∃ k, Under n (score n x+R) x k y
def VolumeAtLeast (n R b : Nat) (x : Normal n) :=
  ∃ Y : Fin b → Normal n, (∀ i, Inside n R x (Y i)) ∧ ∀ i j, Y i=Y j → i=j

theorem low_path {cap : Nat} (path : Walk (RealEdge n) x k y) (cheap : score n x+k<cap) :
    Under n cap x k y := by
  rcases split_at_high cap path with yes|⟨z,i,j,pre,_,sum,high⟩
  · exact yes
  have bound : score n z≤score n x+i :=
    md_walk (clean_labels n) (complete_labels n) (reverse_path pre) (rowGoal n)
  omega

namespace Mark

def site (j i : Nat) : XY := (2*(j:Int)+1,2*(i:Int)+1)
def choice (p k : Nat) : Nat → Nat
  | 0 => k%p
  | j+1 => choice p (k/p) j

theorem choice_small (pos : 0<p) (k j : Nat) : choice p k j<p := by
  induction j generalizing k with
  | zero => exact Nat.mod_lt _ pos
  | succ _ ih => exact ih _

theorem choice_inj (pos : 0<p) (lo : k<p^t) (hi : h<p^t)
    (same : ∀ j, j<t → choice p k j=choice p h j) : k=h := by
  induction t generalizing k h with
  | zero => simp only [Nat.pow_zero] at lo hi; omega
  | succ t ih =>
    have head : k%p=h%p := same 0 (by omega)
    rw [Nat.pow_succ,Nat.mul_comm] at lo hi
    exact Belt.recover head (ih (Belt.pieces pos lo) (Belt.pieces pos hi)
      (fun j hj => same (j+1) (by omega)))

def Written (x y : Normal n) (t : Nat) (f : Nat → Nat) :=
  (∀ j, j<t → ∀ i, ∀ a, x.1 a=east (site j i) →
    y.1 a=if i=f j then south (site j i) else east (site j i)) ∧
  ∀ a, 2*(t:Int)<(x.1 a).1 → y.1 a=x.1 a

theorem outside (q : XY) (d : Nat) (off : q.1≤2*(t:Int) ∨ 2*(t:Int)+2<q.1) :
    turn (site t d) q=q := by
  apply away
  all_goals
    intro e
    have u := congrArg Prod.fst e
    simp only [site,east,far,south] at u
    omega

theorem next_written {f : Nat → Nat} (w : Written x y t f) :
    Written x (image (turn (site t (f t))) y) (t+1) f := by
  constructor
  · intro j lt i a sample
    change turn (site t (f t)) (y.1 a)=_
    by_cases same : j=t
    · subst j
      rw [w.2 a (by rw [sample]; simp [east,site]; omega),sample]
      by_cases hit : i=f t
      · subst i
        rw [if_pos rfl,sent]
      rw [if_neg hit]
      apply away
      all_goals simp [east,far,south,site] <;> omega
    rw [w.1 j (by omega) i a sample]
    apply outside
    left
    split <;> simp [east,south,site] <;> omega
  intro a far
  change turn (site t (f t)) (y.1 a)=_
  rw [w.2 a (by omega)]
  exact outside _ _ (.inr (by omega))


theorem write_stamps (ok : Filled n x) (blank : x.2=(1,1))
    (pos : 0<p) (fit : 2*p≤n) (space : 12*p≤R)
    (count : t≤p) (f : Nat → Nat) (valid : ∀ j, f j<p) :
    ∃ y, Filled n y ∧ y.2=(1,1) ∧ Written x y t f ∧ score n y≤score n x+4*t ∧ Inside n R x y := by
  induction t with
  | zero =>
    exact ⟨x,ok,blank,⟨fun j h => False.elim (Nat.not_lt_zero j h),fun _ _ => rfl⟩,Nat.le_refl _,0,.start (by omega)⟩
  | succ t ih =>
    obtain ⟨y,oy,origin,w,budget,k,pre⟩ := ih (by omega)
    let z := site t (f t)
    have bound := valid t
    have start : InBoard n z := by simp only [InBoard,z,site]; omega
    have room : InBoard n (far z) := by simp only [InBoard,far,z,site]; omega
    have step := carry oy origin start room
    have rise := cheap oy origin start room
    have length : md (1,1) z≤4*p-4 := by simp only [md,z,site]; omega
    refine ⟨image (turn z) y,walk_full oy step,?_,next_written w,by omega,
      k+(md (1,1) z+4+md (1,1) z),?_⟩
    · simp only [image,origin]
      exact fixed (by simp only [patch,z,site]; omega)
    exact pre.join (low_path step (by omega))

theorem inside_inj {g f : Nat → Nat} (ox : Filled n x) (blank : x.2=(1,1))
    (fit : 2*p≤n) (small : ∀ j, f j<p) (a : Written x y p f) (b : Written x y p g)
    (j : Nat) (lt : j<p) : f j=g j := by
  have := small j
  have board : InBoard n (east (site j (f j))) := by simp only [InBoard,east,site]; omega
  have away : east (site j (f j))≠x.2 := by
    rw [blank]
    simp [east,site]
    omega
  obtain ⟨i,sample⟩ := ox.2 _ board away
  have e := (a.1 j lt (f j) i sample).symm.trans (b.1 j lt (f j) i sample)
  rw [if_pos rfl] at e
  by_cases hit : f j=g j
  · exact hit
  rw [if_neg hit] at e
  simp [south,east,site] at e
  omega

end Mark

theorem volume_lower (ox : Filled n x) (blank : x.2=(1,1))
    (pos : 0<p) (fit : 2*p≤n) (space : 12*p≤R) : VolumeAtLeast n R (p^p) x := by
  have avail (i : Fin (p^p)) :=
    Mark.write_stamps ox blank pos fit space (Nat.le_refl p) _ (Mark.choice_small pos i.val)
  let Y := fun i => Classical.choose (avail i)
  have property (i) : Mark.Written x (Y i) p (Mark.choice p i.val) ∧ Inside n R x (Y i) := by
    have data := Classical.choose_spec (avail i)
    exact ⟨data.2.2.1,data.2.2.2.2⟩
  refine ⟨Y,fun i => (property i).2,?_⟩
  intro i j eq
  have first := (property i).1
  rw [eq] at first
  exact Fin.ext (Mark.choice_inj pos i.isLt j.isLt
    (Mark.inside_inj ox blank fit (Mark.choice_small pos i.val) first (property j).1))

#print axioms volume_lower
end Geo.Basin
