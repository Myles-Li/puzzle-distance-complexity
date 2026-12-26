/-
SPDX-License-Identifier: MIT
固定边长的满盘集合能列为无重复有限列表。所用编码允许任意满盘作原点，
不要求满盘可解。若初盘的上部有错位牌，首次抵达分界行以前不能到达目标。
-/
import BasinBottom
import BasinFront
import HeatAverage
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Heat
set_option maxHeartbeats 1400000
variable {n A B L mass h k j : Nat} {x y : Normal n} {ys : List (Normal n)}
  {f : Normal n → Nat}

def C (x y : Normal n) :=
  Filled n y ∧ n/2-1≤md x.2 y.2 ∧ n/2-1≤displacement n x y ∧
  score n y=score n x+displacement n x y

theorem held_ne (off : ∃ i, (x.1 i).1≤(Bottom.base n:Int) ∧ x.1 i≠(rowGoal n).1 i)
    (h : Bottom.Held x y) : y≠rowGoal n := by
  rintro rfl
  obtain ⟨i,r,ne⟩ := off
  rcases h.fixed i with e|⟨past,_⟩
  · exact ne e.symm
  omega

theorem held_ne_ready (ok : Bottom.ready x) (ne : x≠rowGoal n)
    (h : Bottom.Held x y) : y≠rowGoal n := by
  rintro rfl
  apply ne
  refine Prod.ext (funext fun i => ?_) ok.1
  rcases h.fixed i with e|⟨past,_⟩
  · exact e.symm
  exact ok.2 i past

theorem held_ne_score (ok : Bottom.ready x) (positive : 0<score n x)
    (h : Bottom.Held x y) : y≠rowGoal n := by
  rintro rfl
  have e := Bottom.score_change ok h
  rw [zero_score] at e
  omega

theorem all_bound (clean : Distinct ys) (good : ∀ y∈ys, Filled n y) :
    ys.length≤Basin.mass n (Front.limit n) := by
  by_cases nonempty : ∃ x, x∈ys
  · obtain ⟨x,m⟩ := nonempty
    have ox := good x m
    have oy (i : Fin ys.length) := good _ (List.get_mem ys i.val i.isLt)
    have ex (i : Fin ys.length) : ∃ t, Index x (ys.get i) (Front.limit n) t := by
      obtain ⟨t,ticket⟩ := Ink.ticket ox (oy i) rfl (Nat.zero_le _)
      exact ⟨_,_,t,Front.small ox (oy i),ticket,rfl⟩
    let f := fun i => Classical.choose (ex i)
    have hf (i) : Index x (ys.get i) (Front.limit n) (f i) := Classical.choose_spec (ex i)
    apply Ink.distinct_bound f (fun i => (hf i).small)
    intro i j eq
    exact Front.get_unique clean i j (Index.inj ox (oy i) (oy j) (hf i) (eq.symm ▸ hf j))
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y ys => exact False.elim (nonempty ⟨y,by simp⟩)

theorem extend_all (clean : Distinct ys) (good : ∀ y∈ys, Filled n y) :
    ∃ zs : List (Normal n), Distinct zs ∧ ∀ y, y∈zs ↔ Filled n y := by
  generalize e : Basin.mass n (Front.limit n)-ys.length=k
  induction k using Nat.strongInductionOn generalizing ys with
  | ind k ih =>
    by_cases missing : ∃ x, Filled n x ∧ x∉ys
    · obtain ⟨x,ox,old⟩ := missing
      have clean' : Distinct (x::ys) := ⟨old,clean⟩
      have good' (y) (m : y∈x::ys) : Filled n y := by
        rcases List.mem_cons.mp m with rfl|h
        · exact ox
        exact good y h
      have cap := all_bound clean' good'
      rw [List.length_cons] at cap
      exact ih _ (show Basin.mass n (Front.limit n)-(x::ys).length<k by
        rw [List.length_cons];omega) clean' good' rfl
    exact ⟨ys,clean,fun y => ⟨good y,
      fun oy => Classical.byContradiction (fun m => missing ⟨y,oy,m⟩)⟩⟩

theorem all_filled (n : Nat) :
    ∃ ys : List (Normal n), Distinct ys ∧ ∀ y, y∈ys ↔ Filled n y :=
  extend_all (ys:=[]) True.intro (fun _ m => by cases m)

theorem displacement_cap (ox : Filled n x) (oy : Filled n y) :
    displacement n x y≤2*n*n*n := by
  have c := Front.small ox oy
  rw [Front.limit] at c
  have bound := Nat.mul_le_mul_right (2*n) (Nat.sub_le (n*n) 1)
  calc
    displacement n x y ≤ (n*n-1)*(2*n) := by omega
    _ ≤ n*n*(2*n) := bound
    _ = 2*n*n*n := by ac_rfl

#print axioms all_filled
#print axioms held_ne
#print axioms held_ne_ready
#print axioms held_ne_score
end Geo.Basin.Heat

