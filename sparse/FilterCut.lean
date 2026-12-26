-- 固定两端条件在原盘上就是两个静态格集合的命中数。无需额外随机位。
import sparse.FilterSide
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated
open SampleFlux (Cut bit)
variable {n N i j M k b R s J W L a d r t u x y h : Nat} {p q : Cell}
    {C D : Cell → Prop} {A : Board}
variable (g : Guide n k b R s J W)

noncomputable def mask (P : Stub → Prop) (p : Cell) : Bool :=
  @decide (g.table.find p<quota k R J W ∧ P (decode k W (g.table.find p)))
    (Classical.propDecidable _)

theorem mask_on (P : Stub → Prop) (p : Cell) :
    g.mask P p=true ↔ g.table.find p<quota k R J W ∧ P (decode k W (g.table.find p)) := by
  unfold mask
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem mask_sum (P : Stub → Prop) :
    Whole n (fun z => bit (g.mask P z))=counted k R J W P := by
  unfold counted
  rw [←g.table.totalWeight]
  unfold Whole
  apply total_change
  intro i _
  dsimp only [bit,Table.weight]
  by_cases low : g.table.find (square n i)<quota k R J W
  · rw [if_pos low]
    by_cases hit : P (decode k W (g.table.find (square n i)))
    · rw [yes hit,if_pos ((g.mask_on _ _).mpr ⟨low,hit⟩)]
    rw [no hit,if_neg (fun e => hit ((g.mask_on _ _).mp e).2)]
  rw [if_neg low,if_neg (fun e => low ((g.mask_on _ _).mp e).1)]

noncomputable def cut (t r L : Nat) (C D : Cell → Prop) : Cut :=
  ⟨g.mask (preMask R J r (t%J) (first R (t/J) r) L C),
    g.mask (postMask R J (last R (t/J) r) W D)⟩

theorem cut_sizes (r2 : r<2) (lw : L≤W) (t : Nat) (C D : Cell → Prop) :
    (g.cut t r L C D).u n=R*R*(L*cells k C) ∧
    (g.cut t r L C D).v n=quantity R J W*cells k D := by
  have sides := side_both g.z.setup.width (t/J) r
  simp only [cut,Cut.u,Cut.v,g.mask_sum]
  exact ⟨pre_count _ _ sides.1 (Nat.mod_lt _ g.z.setup.stages) r2 lw,
    post_count _ _ _ _ sides.2⟩

def eligible (A : Board) (t r L : Nat) (C D : Cell → Prop) (x : Nat) :=
  g.active A x ∧ (g.offers A).group x=block 2 t r ∧ (g.L x).serial<L ∧
    C ((g.offers A).first x) ∧ D ((g.offers A).last x)

theorem observed (tg : t<bursts R J) (r2 : r<2) (L : Nat) (C D : Cell → Prop) (A : Board) :
    (g.cut t r L C D).count n A =
      total (n*n) (fun x => indicator (g.eligible A t r L C D x)) := by
  unfold Cut.count SampleFlux.hits SampleFlux.tally
  apply total_change
  intro x hx
  let a := preMask R J r (t%J) (first R (t/J) r) L C
  let d := postMask R J (last R (t/J) r) W D
  have iff : (g.mask a (square n x) && g.mask d (A (square n x)))=true ↔
      g.eligible A t r L C D x := by
    rw [Bool.and_eq_true,g.mask_on,g.mask_on]
    by_cases act : g.active A x
    · have dst := (g.slotD act).base.2.2.1
      simp only [eligible,offers,classAt,if_pos act,act,if_true,true_and,request_iff (g.slotL act) _ tg r2]
      change (g.left x<quota k R J W ∧ a (g.L x)) ∧
        (g.right A x<quota k R J W ∧ d (g.D A x)) ↔ _
      simp only [a,d,preMask,postMask,act.1,act.2,dst,true_and]
      exact ⟨fun e => ⟨⟨e.1.1.1,e.1.1.2.1,e.1.1.2.2,e.2.1⟩,e.1.2.1,e.1.2.2,e.2.2⟩,
        fun e => ⟨⟨⟨e.1.1,e.1.2.1,e.1.2.2.1⟩,e.2.1,e.2.2.1⟩,e.1.2.2.2,e.2.2.2⟩⟩
    exact ⟨fun e => False.elim (act ⟨e.1.1,e.2.1⟩),fun e => False.elim (act e.1)⟩
  dsimp only [bit,SampleFlux.both,Cut.srcBits,cut,SampleFlux.image]
  rw [if_pos hx]
  by_cases e : g.eligible A t r L C D x
  · rw [yes e]
    exact if_pos (iff.mpr e)
  rw [no e]
  exact if_neg (fun v => e (iff.mp v))

#print axioms observed
#print axioms cut_sizes
end Ticket.Guide
