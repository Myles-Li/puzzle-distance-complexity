-- SPDX-License-Identifier: MIT
-- 任意两张连通盘只在 L 所列格不同，则可按 n(|L|+5) 计步。从已有归角引理分离出任意目标空格。
import sparse.BoardMean
import SlideFinish
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing SlideCore.Lane
variable {n k : Nat} {a b : Cell} {A B : Board} {L : List Cell}

def diff (L : List Cell) (A B : Board) := ∀ x, A x≠B x → x∈L

theorem inverse (r : Regular n B) : ∃ F : Board, (∀ x, F (B x)=x) ∧ ∀ y, B (F y)=y := by
  have hit (y : Cell) : ∃ x, B x=y := by
    by_cases h : inside n y
    · obtain ⟨x,_,eq⟩ := r.board.onto _ h
      exact ⟨x,eq⟩
    exact ⟨y,Classical.byContradiction (fun v => h (r.ok _ v))⟩
  let F := fun y => (hit y).choose
  have right (y) : B (F y)=y := (hit y).choose_spec
  exact ⟨F,fun x => r.inj (right _),right⟩

theorem apply_label (w : Run n A B a b k) (F : Board) :
    Run n (fun x => F (A x)) (fun x => F (B x)) a b k := by
  induction w with
  | stop p => exact .stop p
  | step p q d _ ih => exact .step p q d ih

theorem reserve (hn : 5≤n) (a b : Cell) :
    ∃ u v, inside n u ∧ inside n v ∧ a≠u ∧ a≠v ∧ b≠u ∧ b≠v ∧ u≠v := by
  let r := if a.1≠0 ∧ b.1≠0 then 0 else if a.1≠1 ∧ b.1≠1 then 1 else 2
  have ar : a.1≠r ∧ b.1≠r ∧ r<n := by dsimp only [r];repeat' first | omega | split
  exact ⟨(r,0),(r,1),⟨ar.2.2,by simp;omega⟩,⟨ar.2.2,by simp;omega⟩,
    fun h => ar.1 (congrArg Prod.fst h),fun h => ar.1 (congrArg Prod.fst h),
    fun h => ar.2.1 (congrArg Prod.fst h),fun h => ar.2.1 (congrArg Prod.fst h),
    fun h => (by decide : (0:Nat)≠1) (congrArg Prod.snd h)⟩

theorem short_id (hn : 5≤n) (w : Run n A id a b k) (h : On L A) :
    Run n A id a b (rate n*(L.length+5)) := by
  by_cases eq : a=b
  · subst a
    exact (Finishing.anchored hn ⟨_,w⟩ h).weaken (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨u,v,hu,hv,au,av,bu,bv,uv⟩ := reserve hn a b
  have step := local_transport.1 A (whole hn) (here w.src) (here w.dst) (here hu) (here hv)
    eq au av bu bv uv
  have cover : On (u::v::a::b::L) (SlideCore.jump a b u v A) := by
    intro z hz
    by_cases omit : z∈u::v::a::b::L
    · exact omit
    simp only [List.mem_cons,not_or] at omit
    have e : A z=z := Classical.byContradiction (fun t => omit.2.2.2.2 (h _ t))
    have e0 : swap a b A z=z := (sw_away _ omit.2.2.1 omit.2.2.2.1).trans e
    unfold SlideCore.jump at hz
    split at hz
    · exact False.elim (hz ((sw_away _ omit.1 omit.2.1).trans e0))
    exact False.elim (hz e0)
  have tail := Finishing.anchored hn ⟨_,step.reverse.trans w⟩ cover
  apply (step.trans tail).weaken
  change rate n+rate n*(L.length+4) ≤ rate n*(L.length+5)
  rw [show L.length+5=(L.length+4).succ by omega,Nat.mul_succ (rate n) (L.length+4),Nat.add_comm]
  exact Nat.le_refl _

theorem jump_span (hn : 5≤n) (w : Run n A B a b k) (r : Regular n B) (h : diff L A B) :
    Run n A B a b (rate n*(L.length+5)) := by
  obtain ⟨F,l,r⟩ := inverse r
  have eq : (fun x => F (B x))=id := funext l
  have z := apply_label w F
  rw [eq] at z
  have c : On L (fun x => F (A x)) := by
    intro x ne
    exact h x (fun e => ne ((congrArg F e).trans (l x)))
  have short := apply_label (short_id hn z c) B
  simpa only [id,r] using short
end BoardSpread
#print axioms BoardSpread.jump_span
