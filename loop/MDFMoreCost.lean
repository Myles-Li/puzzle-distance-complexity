-- SPDX-License-Identifier: MIT
-- 由实际输出边长统一控制源表计费、扩展赋值及方向编码。
import MDFMoreSend
namespace MDBudget.Named
open MDJoin PriorityBoard
set_option maxHeartbeats 700000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000

theorem cap_room (b : Bool) (v r : Nat) :
    Forward.cap b (v+1) (r+1)≤ceiling (FromShort.span b v r)+Extra.extendCost (v+1) (r+1) := by
  cases b
  · have e : FromShort.span false v r=size (v+1) (r+1) := by
      simp only [FromShort.span,size,Bool.false_eq_true,if_false]
      omega
    rw [e,Forward.cap,if_neg (by decide : false≠true)]
    have t := price (v+1) (r+1) 0 (by omega)
    omega
  have e : FromShort.span true v r=size ((v+1)+(r+1)+1) ((v+1)+4*(r+1)) := by
    simp only [FromShort.span,size,if_true]
    omega
  rw [e,Forward.cap,if_pos rfl]
  have t := extended (v+1) (r+1) 0 (by unfold Extra.cap;omega)
  unfold extendedCost at t
  omega

theorem local_room (v r l n : Nat) (len : 32*l≤n*n) (w : 100*(v+r+1)≤n) :
    FromShort.cost v r+((v+3)*v+2*v+3)+Extra.extendCost (v+1) (r+1)+2*l+3≤n*n := by
  have t := Nat.mul_le_mul w w
  rw [MDGrid.four_mul] at t
  have a := Nat.zero_le (v*v)
  have u := Nat.zero_le (v*r)
  have k := Nat.zero_le (r*r)
  simp only [FromShort.cost,Extra.extendCost,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc,Nat.mul_comm r v] at t ⊢
  omega

def sendCost (n : Nat) := 905*((n*n+1)*(n*n+1))+5*(n*n)

theorem price_word (b : Bool) (v r l : Nat)
    (len : 32*l≤FromShort.span b v r*FromShort.span b v r) :
    budget v r+writingCost b v r+2*l+3≤sendCost (FromShort.span b v r) := by
  have w : 100*(v+r+1)≤FromShort.span b v r := by
    cases b <;> simp [FromShort.span] <;> omega
  have u := local_room v r l _ len w
  have t := prefixCost b v r
  have c := cap_room b v r
  unfold ceiling at c
  unfold writingCost sendCost
  omega

theorem send_time (s : Form) (h : Well s) (b : Bool) (p : Puzzle) (e : (issue s b).val=some p)
    (x : Name s → Bool) (q : Satisfies s x) : (send s b (answer s x)).time≤sendCost p.n := by
  have t := bounded b (source s h) x ((direct s h x).mpr q)
  have i : (source s h).atoms.seq.length=s.names.length := atom_count s h
  have j : (source s h).clauses.seq.length=s.rows.length := MDFlow.finite_size _
  have r := Option.some.inj (e.symm.trans (accepted s b h).1)
  dsimp only at t
  rw [i,j] at t
  rw [r,sideSize s b h]
  exact Nat.le_trans (sent s h b x q).2 (price_word b _ _ _ t)

#print axioms send_time
end MDBudget.Named
