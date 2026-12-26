-- 把槽上的指定条件分解为对时段、小段、角色、序号和大箱的独立有限求和。
import sparse.OfferSource
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated
variable {n N i j M k b R s J W L a d r t u x y : Nat} {p q : Stub} {A : Board}

noncomputable def indicator (p : Prop) := @ite Nat p (Classical.propDecidable p) 1 0
theorem yes {p : Prop} (h : p) : indicator p=1 := by unfold indicator;rw [if_pos h]
theorem no {p : Prop} (h : ¬p) : indicator p=0 := by unfold indicator;rw [if_neg h]
theorem conjunction (p q : Prop) : indicator (p ∧ q)=indicator p * indicator q := by
  by_cases h : p
  · rw [yes h,Nat.one_mul]
    simp only [h,true_and]
  rw [no h,Nat.zero_mul,no (fun e => h e.1)]

theorem same_indicator {p q : Prop} (h : p↔q) : indicator p=indicator q :=
  congrArg indicator (propext h)

theorem positive {p : Prop} : 0<indicator p ↔ p := by
  by_cases h : p
  · rw [yes h];exact iff_of_true (by decide) h
  rw [no h];exact iff_of_false (by decide) h

theorem point (i : Nat) (lt : i<n) :
    total n (fun j => indicator (j=i))=1 := by
  rw [show 1=if i<n then 1 else 0 from (if_pos lt).symm,←one_cell]
  apply total_change
  intro j _
  by_cases e : j=i
  · rw [if_pos e,yes e]
  rw [if_neg e,no e]

theorem serial_count (le : L≤W) : total W (fun j => indicator (j<L))=L := by
  have e := split_total L (W-L) (fun j => indicator (j<L))
  rw [Nat.add_sub_of_le le] at e
  rw [e]
  have g : total L (fun j => indicator (j<L))=L :=
    Eq.trans (total_change L (g:=fun _ => 1) (fun j hj => yes hj)) (by rw [total_const,Nat.mul_one])
  rw [g,show total (W-L) (fun j => indicator (L+j<L))=0 from
    Eq.trans (total_change _ (fun _ _ => no (by omega))) (zero_total _),Nat.add_zero]

theorem split_index (n d : Nat) (f : Nat → Nat) :
    total (n*d) f=total n (fun i => total d (fun j => f (block d i j))) := by
  have h := split_rows n d (fun z => f (coord d z))
  simpa only [square_eq,coord,square,bmake] using h

theorem stub_sum (k W G : Nat) (f : Stub → Nat) :
    total (live k W G) (fun i => f (decode k W i)) =
      total G (fun z => total 2 (fun r => total W (fun w =>
      total (k*k) (fun c => f ⟨z,r,w,square k c⟩)))) := by
  rw [live,split_index]
  apply total_change
  intro z zg
  rw [batch,split_index]
  apply total_change
  intro r r2
  rw [line,split_index]
  apply total_change
  intro w ww
  apply total_change
  intro i hi
  let q : Stub := ⟨z,r,w,square k i⟩
  have v : q.valid k W G := ⟨zg,r2,ww,square_inside hi⟩
  have eq := Stub.round v
  simp only [q,Stub.code,square_eq,batch,line] at eq
  rw [eq]

noncomputable def cells (k : Nat) (C : Cell → Prop) :=
  total (k*k) (fun i => indicator (C (square k i)))

noncomputable def counted (k R J W : Nat) (p : Stub → Prop) :=
  total (quota k R J W) (fun i => indicator (p (decode k W i)))

theorem factor (k R J : Nat) (le : L≤W) (p : Nat → Nat → Prop) (C : Cell → Prop) :
    counted k R J W (fun q => p q.burst q.owner ∧ q.serial<L ∧ C q.cell) =
      total (bursts R J) (fun x => total 2 (fun r => indicator (p x r))) * (L*cells k C) := by
  rw [counted,quota,lengths,stub_sum k W _ (fun q => indicator (p q.burst q.owner ∧ q.serial<L ∧ C q.cell))]
  simp only [conjunction,total_mul,cells]
  have serial : total W (fun j => indicator (j<L)*cells k C)=L*cells k C := by
    simp only [Nat.mul_comm _ (cells k C),total_mul,serial_count le]
  have right (m : Nat) (f : Nat → Nat) (r : Nat) :
      total m (fun j => f j*r)=total m f*r := by
    simp only [Nat.mul_comm _ r,total_mul]
  simp only [cells] at serial
  simp only [serial,right]

#print axioms factor
end Ticket
