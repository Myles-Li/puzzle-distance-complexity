-- 统计检验总量至多 64u^36。过筛后，典型性分母取 2^⌊u²/2⌋。
import sparse.CrossPanels
import sparse.CrossLevels
import sparse.AverageDirect
namespace Ticket.Fold.Unit
open SlideCore SharedGrid Freight SharedLine Rated ExactShift
open SampleFlux (Roster opt rawMD readers wins legal_md)
open Ticket.Scale (Est)
variable {n u i j x l M : Nat} {B : Nat → Board} {A : Board} {p : Cell}

abbrev Fixed (n u : Nat) :=
  Guide n (bins u) (bulk n u) (res u) (pitch n u) (packets n u) (stages u) (foldSide u)
def check (e : Big n u) (g : Fixed n u) :=
  g.regularSet (panels u e.pos) (minLoad u) (4096*u^48)

def factorE (u : Nat) := 2^(fail u/2)
def testCount (u : Nat) := 2*u^32

namespace Big
theorem ext_count (e : Big n u) (i : Nat) (ih : i≤10) :
    (panels u e.pos).extent (blocks (res u) (stages u)) i≤testCount u := by
  rw [Pieces.extent,Pieces.area,burst_base,Nat.mul_assoc,testCount]
  change 2*(base u*(u^i*u^i))≤2*u^32
  rw [base,←Nat.pow_add,←Nat.pow_add]
  exact Nat.mul_le_mul_left _ (e.raise (by omega))

theorem full_count (e : Big n u) :
    Guide.checks (bins u) (foldSide u) (res u) (stages u)+11*(testCount u+testCount u) ≤
      64*u^36 := by
  have p : base u*(2*(bins u*(bins u*(bins u*2))))=4*u^36 := by
    have q : u^36=base u*(bins u*(bins u*bins u)) := by
      unfold base bins;simp only [←Nat.pow_add]
    rw [q,show 4=2*2 by decide];ac_rfl
  have r : base u*(2*((bins u*foldSide u*(bins u*foldSide u))*2))=4*u^32 := by
    have q : u^32=base u*(bins u*foldSide u*(bins u*foldSide u)) := by
      unfold base bins foldSide;simp only [←Nat.pow_add]
    rw [q,show 4=2*2 by decide];ac_rfl
  have z := e.raise (i:=32) (j:=36) (by decide)
  rw [Guide.checks,burst_base,p,r,testCount];omega

theorem enough_power (e : Big n u) : u≤2^u ∧ 128*u≤fail u := by
  have := e.large
  have z := Ticket.Scale.pow64 (show 16≤u by omega)
  refine ⟨by omega,?_⟩
  rw [fail,Nat.pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem all_count (e : Big n u) :
    factorE u*(Guide.checks (bins u) (foldSide u) (res u) (stages u)+11*(testCount u+testCount u))
      ≤2^(fail u) := by
  obtain ⟨u2,big⟩ := e.enough_power
  have := e.large
  refine Nat.le_trans (Nat.mul_le_mul_left _ e.full_count) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left u2 36))) ?_
  rw [factorE,←Nat.pow_mul,show 64=2^6 by decide,←Nat.pow_add,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem denominator (e : Big n u) : u*u≤factorE u := by
  obtain ⟨u2,big⟩ := e.enough_power
  refine Nat.le_trans (Nat.mul_le_mul u2 u2) ?_
  rw [factorE,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem exp_sample (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    factorE u*total M (fun i => indicator (¬check e g (B i))) ≤ M :=
  (g.robust _ roster e.margins e.drift_high e.ext_count e.real_bound).discard e.all_count

theorem exp_legal (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    factorE u*SampleFlux.weighted n M B (fun A => indicator (¬check e g A)) ≤ 2*readers n M B :=
  Ticket.Guide.legal_filter (x:=1) roster e.nbig (by rw [Nat.one_mul];exact e.exp_sample g roster)

theorem frequent (e : Big n u) (g : Fixed n u) (roster : Roster (Regular n) M B) :
    (u*u)*total M (fun i => indicator (¬check e g (B i)))≤M :=
  Nat.le_trans (Nat.mul_le_mul_right _ e.denominator) (e.exp_sample g roster)

#print axioms exp_legal
#print axioms frequent
end Big
end Ticket.Fold.Unit

