/-
SPDX-License-Identifier: MIT
低温情形。空格在右下角，下半盘全部就位。在首次到达下半盘最上面一行时，
当前曼哈顿和的增量恰为相对初盘的总位移，且空格和全体数字块的位移都足够大。
-/
import BasinCold
import BasinAccess
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Bottom
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def base (n : Nat) := n-n/2

def ready (x : Normal n) :=
  x.2=(rowGoal n).2 ∧ ∀ i, (base n : Int)<(x.1 i).1 → x.1 i=(rowGoal n).1 i

def past (y : Normal n) := y.2.1≤(base n : Int)+1

structure Held (x y : Normal n) : Prop where
  full : Filled n y
  sum : loadOf n x+potential x.2=loadOf n y+potential y.2
  fixed : ∀ i, y.1 i=x.1 i ∨ (base n : Int)<(x.1 i).1 ∧ (base n : Int)<(y.1 i).1

theorem seed (ox : Filled n x) : Held x x := ⟨ox,rfl,fun _ => .inl rfl⟩

theorem step (h : Held x y) (before : ¬past y) (e : RealEdge n y z) : Held x z := by
  refine ⟨advance h.full e,h.sum.trans (step_balance e),?_⟩
  have move := e.2.2.1
  unfold past at before
  unfold Adj at move
  have bound : (base n:Int)<z.2.1 := by omega
  intro i
  rw [e.2.2.2.1]
  by_cases moved : y.1 i=z.2
  · have started : (base n:Int)<(x.1 i).1 := by
      rcases h.fixed i with eq|⟨old,_⟩
      · rw [←eq,moved]
        exact bound
      exact old
    exact .inr ⟨started,by simp only [scatter,if_pos moved];omega⟩
  simpa [scatter,moved] using h.fixed i

theorem score_change (ok : ready x) (h : Held x y) :
    score n y=score n x+displacement n x y := by
  have identity : weight (rowGoal n) y=fun i => weight (rowGoal n) x i+weight x y i := by
    funext i
    unfold weight
    rcases h.fixed i with e|⟨old,_⟩
    · rw [e]
      simp [md]
    rw [ok.2 i old]
    simp [md]
  rw [score,manhattan,identity,total_add]
  rfl

theorem crossing (ok : ready x) (h : Held x y) (hit : past y) :
    Filled n y ∧ n/2-1≤md x.2 y.2 ∧ n/2-1≤displacement n x y ∧
      score n y=score n x+displacement n x y := by
  have low := deficit y x
  have symm : displacement n y x=displacement n x y := by
    have eq : weight y x=weight x y := funext fun _ => md_symm _ _
    rw [displacement,manhattan,eq]
    rfl
  rw [symm] at low
  have eq := h.sum
  have pos := h.full.1.blank
  refine ⟨h.full,?_,?_,score_change ok h⟩
  all_goals
    simp only [ok.1,past,base,rowGoal,potential,InBoard,md] at hit pos eq ⊢
    omega

theorem split (ox : Filled n x) (p : Walk (RealEdge n) x k y) :
    (Held x y ∧ ¬past y) ∨
    ∃ u i j, Walk (RealEdge n) x i u ∧ Walk (RealEdge n) u j y ∧ i+j=k ∧ Held x u ∧ past u := by
  induction p with
  | root =>
    by_cases e : past x
    · exact .inr ⟨x,0,0,.root,.root,rfl,seed ox,e⟩
    exact .inl ⟨seed ox,e⟩
  | @snoc k y z p e ih =>
    rcases ih with ⟨h,before⟩|⟨u,i,j,pre,post,len,kept,hit⟩
    · have next := step h before e
      by_cases now : past z
      · exact .inr ⟨z,k+1,0,.snoc p e,.root,rfl,next,now⟩
      exact .inl ⟨next,now⟩
    exact .inr ⟨u,i,j+1,pre,.snoc post e,by omega,kept,hit⟩

theorem event (ox : Filled n x) (ok : ready x) (p : Walk (RealEdge n) x k y)
    (hit : past y) :
    ∃ u i j, Walk (RealEdge n) x i u ∧ Walk (RealEdge n) u j y ∧ i+j=k ∧
      Filled n u ∧ n/2-1≤md x.2 u.2 ∧ n/2-1≤displacement n x u ∧
      score n u=score n x+displacement n x u := by
  obtain ⟨u,i,j,a,b,len,h,now⟩ := (split ox p).resolve_left (fun e => e.2 hit)
  exact ⟨u,i,j,a,b,len,crossing ok h now⟩

#print axioms step
#print axioms crossing
#print axioms event
end Geo.Basin.Bottom
