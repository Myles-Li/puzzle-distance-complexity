-- SPDX-License-Identifier: MIT
-- 从连接槽数精确推到原输入的规模。适用于空公式、空子句、重名与未出现的量化位。
import LoopQSlots
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)

open SAT (Clause Port names numbered)
set_option maxHeartbeats 900000

def lost : Raw → Nat
  | [] => 0
  | c::cs => loss c + lost cs

theorem names_step (c : Clause) :
    (names (c::cs)).length=c.length+(names cs).length := by
  rw [names,names,List.length_map,List.length_map]
  exact List.length_append _ _

theorem losses : 3*lost cs≤(names cs).length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [lost,names_step]
    have h := loss_low c
    omega

theorem sum_blocks (f : Nat → Int) (m k : Nat) :
    isum f (nums (m+k))=isum f (nums m)+isum (fun i => f (m+i)) (nums k) := by
  induction k with
  | zero => simp [nums,isum]
  | succ k ih =>
    rw [Nat.add_succ,nums,nums,isum,isum,ih]
    omega

theorem sum_get {f : Nat → Int}
    (h : ∀ j c, cs.get? j=some c → f j+(loss c : Int)=3+(c.length : Int)) :
    isum f (nums cs.length)+(lost cs : Int)=3*(cs.length : Int)+((names cs).length : Int) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have a := h 0 c rfl
    have b := ih (f:=fun j => f (1+j)) (by
      intro j t e
      dsimp only
      rw [Nat.add_comm]
      exact h (j+1) t e)
    rw [List.length_cons,lost,names_step,show cs.length.succ=1+cs.length by omega,sum_blocks]
    have z : isum f (nums 1)=f 0 := by simp [nums,isum]
    rw [z]; omega

theorem exact_slots {cs : Raw} (h : Three cs) :
    slotsUsed (protect cs) (protect cs).vars + (lost cs : Int) =
      3*(cs.length : Int)+((names cs).length : Int)+1 := by
  let f := fun j => (arity (protectedC cs j) : Int)
  have s : ∀ j c, cs.get? j=some c →
      f j + f (cs.length+j)+(loss c : Int)=3+(c.length : Int) := by
    intro j c e
    have u := SAT.get_mem e
    have lt : j<cs.length := by
      apply Nat.lt_of_not_ge
      intro w
      have z := List.get?_eq_none.mpr w
      rw [e] at z
      cases z
    have a := pair_reduce cs lt
    have b := tail_count cs e (h c u)
    dsimp only [f]
    rw [protectedC,if_pos lt,protectedC,if_neg (by omega),if_pos (by omega),
        show cs.length+j-cs.length=j by omega]
    omega
  have a := sum_get cs (f:=fun j => f j+f (cs.length+j)) s
  rw [isum_add f (fun j => f (cs.length+j))] at a
  have last : f (cs.length+cs.length)=1 := by
    dsimp only [f]
    rw [protectedC,if_neg (by omega),if_neg (by omega)]
    rfl
  rw [slots_sum,show 2*cs.length=cs.length+cs.length by omega]
  change isum f _ + _=_
  rw [nums,isum,last,sum_blocks]
  omega

theorem pad_names (q : Nat) :
    (names (padded cs q)).length=(names cs).length+2*q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [padded,names_step,ih,show (taut q).length=2 from rfl]; omega

theorem pad_losses (q : Nat) : lost (padded cs q)=lost cs := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [padded,lost,ih,show loss (taut q)=0 from rfl,Nat.zero_add]

theorem exact_count (q : Nat) {cs : Raw} (h : Three cs) :
    (net cs q).vs.length+9*lost cs =
      45*cs.length+21*(names cs).length+87*q+27 := by
  have a := exact_slots (pad_three cs q h)
  have b := size_exact cs q
  unfold form at b
  rw [pad_losses,pad_length,pad_names] at a
  have u : (protect (padded cs q)).vars=
      (names cs).length+2*q+(cs.length+q)+1 := by
    simp only [protect,slack,pad_names,pad_length]
  have v : (protect (padded cs q)).clauses=2*(cs.length+q)+1 := by
    simp only [protect,pad_length]
  rw [v] at b
  omega

theorem sharp (q : Nat) {cs : Raw} (h : Three cs) :
    45*cs.length+18*(names cs).length+87*q+27≤(net cs q).vs.length ∧
    (net cs q).vs.length≤45*cs.length+21*(names cs).length+87*q+27 ∧
    (net cs q).vs.length≤108*cs.length+87*q+27 ∧
    86*(net cs q).ids.length+27≤(net cs q).base.length := by
  have u := losses cs
  have v := exact_count q h
  have w := SAT.name_bound h
  have t := size_base cs q
  have e : (net cs q).ids.length=q := ids_len q
  omega

-- 给定任意子句总数和通用位数，最长与最短的编译点表都可达到。
def copies (c : Clause) : Nat → Raw
  | 0 => []
  | j+1 => c :: copies c j

theorem copy_spec (c : Clause) (w : c.length≤3) (m : Nat) :
    Three (copies c m) ∧ (copies c m).length=m ∧
    (names (copies c m)).length=m*c.length ∧ lost (copies c m)=m*loss c := by
  induction m with
  | zero => exact ⟨(fun _ h => nomatch h),rfl,by simp [copies,names],by simp [copies,lost]⟩
  | succ m ih =>
    rw [copies]
    refine ⟨?_,?_⟩
    · intro p t
      rcases List.mem_cons.mp t with rfl|t
      · exact w
      exact ih.1 p t
    rw [List.length_cons,names_step,lost,ih.2.1,ih.2.2.1,ih.2.2.2,Nat.succ_mul,Nat.succ_mul]
    omega

theorem attained (m q : Nat) :
    (∃ cs : Raw, Three cs ∧ cs.length=m ∧ (net cs q).vs.length=45*m+87*q+27) ∧
    (∃ cs : Raw, Three cs ∧ cs.length=m ∧ (net cs q).vs.length=108*m+87*q+27) := by
  have a := copy_spec [] (by decide) m
  have b := copy_spec [(0,true),(1,true),(2,true)] (by decide) m
  constructor
  · refine ⟨_,a.1,a.2.1,?_⟩
    have t := exact_count q a.1
    rw [a.2.1,a.2.2.1,a.2.2.2] at t
    simp [loss] at t
    omega
  refine ⟨_,b.1,b.2.1,?_⟩
  have t := exact_count q b.1
  rw [b.2.1,b.2.2.1,b.2.2.2] at t
  simp [loss] at t
  omega

end LoopLock.Quant
#print axioms LoopLock.Quant.exact_slots
#print axioms LoopLock.Quant.exact_count
#print axioms LoopLock.Quant.sharp
#print axioms LoopLock.Quant.attained

