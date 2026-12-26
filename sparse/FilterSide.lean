-- 一个指定起点余类在每个角色下对应 R² 个时段。指定小段只取每时段的一个小段。
import sparse.FilterShape
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated
variable {n N i j M k b R s J W L a d r t u x y h : Nat} {p q : Cell}

theorem phase_count (xR : x<R*R) (r : Nat) :
    total (phases R) (fun i => indicator (first R i r=x))=R*R := by
  by_cases e : r=0
  · refine Eq.trans (total_change _ ?_) (row_cells xR)
    intro i hi
    rw [first,if_pos e,sides,Nat.mod_eq_of_lt hi]
  refine Eq.trans (total_change _ ?_) (col_cells xR)
  intro i hi
  rw [first,if_neg e,sides,Nat.mod_eq_of_lt hi]

theorem full_bursts (xR : x<R*R) (r J : Nat) :
    total (bursts R J) (fun i => indicator (first R (i/J) r=x))=J*(R*R) := by
  rw [bursts,split_index]
  have step (t) :
      total J (fun i => indicator (first R (block J t i/J) r=x)) =
        J*indicator (first R t r=x) := by
    rw [←total_const J]
    exact total_change _ (fun _ hi => by rw [bdiv hi])
  simp only [step,total_mul,phase_count xR]

theorem selected_bursts (xR : x<R*R) (tj : t<J) (r : Nat) :
    total (bursts R J) (fun i => indicator (i%J=t ∧ first R (i/J) r=x))=R*R := by
  rw [bursts,split_index]
  refine Eq.trans (total_change _ ?_) (phase_count xR r)
  intro z _
  have e : total J (fun i => indicator (block J z i%J=t ∧ first R (block J z i/J) r=x)) =
      total J (fun i => indicator (first R z r=x)*indicator (i=t)) := by
    apply total_change
    intro i hi
    rw [bmod hi,bdiv hi,conjunction,Nat.mul_comm]
  rw [e,total_mul,point _ tj,Nat.mul_one]

theorem select_role (r2 : r<2) (p : Nat → Prop) :
    total 2 (fun u => indicator (u=r ∧ p u))=indicator (p r) := by
  have e : total 2 (fun u => indicator (u=r ∧ p u)) =
      total 2 (fun u => indicator (p r)*indicator (u=r)) := by
    apply total_change
    intro i _
    by_cases h : i=r
    · rw [h,conjunction,yes rfl,Nat.one_mul,Nat.mul_one]
    rw [conjunction,no h,Nat.zero_mul,Nat.mul_zero]
  rw [e,total_mul,point _ r2,Nat.mul_one]

theorem select_bursts (xR : x<R*R) (tj : t<J) (r2 : r<2) :
    total (bursts R J) (fun i => total 2 (fun u =>
      indicator (u=r ∧ i%J=t ∧ first R (i/J) u=x)))=R*R := by
  refine Eq.trans (total_change _ ?_) (selected_bursts xR tj r)
  intro i _
  exact select_role r2 (fun u => i%J=t ∧ first R (i/J) u=x)

theorem accept_bursts (xR : x<R*R) (J : Nat) :
    total (bursts R J) (fun i => total 2 (fun u =>
      indicator (first R (i/J) u=x)))=2*(J*(R*R)) := by
  rw [transpose _ _ (fun i u => indicator (first R (i/J) u=x))]
  simp only [full_bursts xR,total_const]

def preMask (R J r t x L : Nat) (C : Cell → Prop) (q : Stub) :=
  (q.owner=r ∧ q.part J=t ∧ q.home R J=x) ∧ q.serial<L ∧ C q.cell
def postMask (R J y W : Nat) (C : Cell → Prop) (q : Stub) :=
  q.home R J=y ∧ q.serial<W ∧ C q.cell

theorem pre_count (k : Nat) (C : Cell → Prop) (xR : x<R*R) (tj : t<J) (r2 : r<2) (lw : L≤W) :
    counted k R J W (preMask R J r t x L C)=R*R*(L*cells k C) := by
  have e := factor k R J lw
    (fun i u => u=r ∧ i%J=t ∧ first R (i/J) u=x) C
  rw [select_bursts xR tj r2] at e
  exact e

theorem post_count (k J W : Nat) (C : Cell → Prop) (yR : y<R*R) :
    counted k R J W (postMask R J y W C)=quantity R J W*cells k C := by
  have e := factor k R J (Nat.le_refl W) (fun i u => first R (i/J) u=y) C
  rw [accept_bursts yR] at e
  refine e.trans ?_
  unfold quantity
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

#print axioms pre_count
#print axioms post_count
end Ticket
