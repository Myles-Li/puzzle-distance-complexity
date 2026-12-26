-- 任意一对折叠区域的提议数就是原盘两个静态集合的命中数，已显式求出集合大小。
import sparse.CrossJoin
import sparse.FilterCut
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)

open SampleFlux (bit)
noncomputable def mask (P : Slip → Prop) (p : Cell) : Bool :=
  @decide (g.table.find p<quota k R Q ∧ P (read k R (g.table.find p)))
    (Classical.propDecidable _)

theorem mask_on (P : Slip → Prop) (p : Cell) :
    g.mask P p=true ↔ g.table.find p<quota k R Q ∧ P (read k R (g.table.find p)) := by
  unfold mask
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem mask_sum (P : Slip → Prop) :
    Whole n (fun z => bit (g.mask P z))=weighted k R Q P := by
  unfold weighted
  rw [←g.table.totalWeight]
  unfold Whole
  apply total_change
  intro i _
  dsimp only [bit,Table.weight]
  by_cases low : g.table.find (square n i)<quota k R Q
  · rw [if_pos low]
    by_cases hit : P (read k R (g.table.find (square n i)))
    · rw [yes hit,if_pos ((g.mask_on _ _).mpr ⟨low,hit⟩)]
    rw [no hit,if_neg (fun e => hit ((g.mask_on _ _).mp e).2)]
  rw [if_neg low,if_neg (fun e => low ((g.mask_on _ _).mp e).1)]


noncomputable def cut (t r L : Nat) (U V : Cell → Prop) : SampleFlux.Cut :=
  ⟨g.mask (leftMask (Cut g.z) D Q J t r L (fixed (pinAt R (t/J)) r) U),
    g.mask (stampMask D (1-r) (fixed (pinAt R (t/J)) (1-r)) V)⟩

theorem cut_sizes (tz : t<blocks R J) (r2 : r<2) (lw : L≤(Cut g.z).width t)
    (U V : Cell → Prop) :
    (g.cut t r L U V).u n=R*L*cells (k*D) U ∧
    (g.cut t r L U V).v n=quantity R Q*cells (k*D) V := by
  have sides : inside R (pinAt R (t/J)) := (pins g.z.setup.width _).good
  simp only [cut,SampleFlux.Cut.u,SampleFlux.Cut.v,g.mask_sum]
  exact ⟨left_count g.sq k g.z.setup.stages tz lw r2 (fixed_ok sides r) U,
    right_count g.sq k Q (1-r) (fixed_ok sides _) V⟩

def eligible (A : Board) (t r L : Nat) (U V : Cell → Prop) (x : Nat) :=
  g.active A x ∧ (g.offers A).group x=block 2 t r ∧ g.offset A x<L ∧
    U ((g.offers A).first x) ∧ V ((g.offers A).last x)

theorem observed (tg : t<blocks R J) (r2 : r<2) (L : Nat) (U V : Cell → Prop) (A : Board) :
    (g.cut t r L U V).count n A =
      total (n*n) (fun x => indicator (g.eligible A t r L U V x)) := by
  unfold SampleFlux.Cut.count SampleFlux.hits SampleFlux.tally
  apply total_change
  intro x hx
  let a := leftMask (Cut g.z) D Q J t r L (fixed (pinAt R (t/J)) r) U
  let d := stampMask D (1-r) (fixed (pinAt R (t/J)) (1-r)) V
  have iff : (g.mask a (square n x) && g.mask d (A (square n x)))=true ↔
      g.eligible A t r L U V x := by
    rw [Bool.and_eq_true,g.mask_on,g.mask_on]
    by_cases act : g.active A x
    · change (g.left x<quota k R Q ∧ a (g.Ls x)) ∧
        (g.right A x<quota k R Q ∧ d (g.Rs A x)) ↔ _
      simp only [act.1,act.2,true_and]
      rw [mask_pair g.z.setup (g.slotL act) (g.slotD act) tg r2 D L U V]
      simp only [eligible,offers,offset,classAt,if_pos act,act,if_true,true_and,Cut]
      by_cases eq : ask g.z.setup (g.Ls x) (g.Rs A x)=block 2 t r
      · simp only [eq,bdiv r2,true_and]
      simp only [eq,false_and]
    exact ⟨fun e => False.elim (act ⟨e.1.1,e.2.1⟩),fun e => False.elim (act e.1)⟩
  dsimp only [bit,SampleFlux.both,SampleFlux.Cut.srcBits,cut,SampleFlux.image]
  rw [if_pos hx]
  by_cases e : g.eligible A t r L U V x
  · rw [yes e]
    exact if_pos (iff.mpr e)
  rw [no e]
  exact if_neg (fun v => e (iff.mp v))

#print axioms observed
#print axioms cut_sizes
end Ticket.Fold.Guide


