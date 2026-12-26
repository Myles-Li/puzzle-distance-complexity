-- SPDX-License-Identifier: MIT
-- 回答位数以全部左右顶点数来界定，含空图和出现平行边的情形。
import MDFTripleBudget
import MDFAnswerTape
import MDFShortest
namespace MDBudget.Answer
open MDFlow MDFlow.Bip MDFlow.Bip.Source
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem graph_bound {L R E : Type} [DecidableEq L] [DecidableEq R]
    (G : Graph L R E) : number G<2^(Bipartite.v G) := by
  have h : number G≤(allSets G).seq.length :=
    distinct_le (apart_keep (allSets G).clean (validSet G)) (fun s _ => (allSets G).every s)
  rw [allSets,pairs_len] at h
  change number G≤(bits G.right.seq).length*(bits G.left.seq).length at h
  rw [bits_len,bits_len,Nat.mul_comm,←Nat.pow_add] at h
  have u : 0<2^(G.left.seq.length+G.right.seq.length) := Nat.pow_pos (by decide)
  rw [Bipartite.v,Nat.pow_succ]
  omega

variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

theorem oracle_bound :
    oracle F<2^(FromTriple.vertices (n F) (m F)) := by
  rw [oracle,MDCalls.BIS.counted,←(FromTriple.order F).1]
  exact graph_bound _

def tape := Binary.bits (FromTriple.vertices (n F) (m F)) (oracle F)

theorem tape_ok :
    (tape F).length=FromTriple.vertices (n F) (m F) ∧ Binary.value (tape F)=oracle F :=
  ⟨Binary.bits_length _ _,Binary.bits_value _ _ (oracle_bound F)⟩

def decode (f : FromTriple.Formula I J) (xs : List Bool) : Bill (List Bool) :=
  let d := Input.size f.atoms
  let k := 2*d.val+1
  let z := Binary.block (k*d.val) k xs
  ⟨z.val,d.time+z.time+1⟩

def cap (d : Nat) := (2*d+1)*d+3*d+6

theorem decode_ok (xs : List Bool) (h : Binary.value xs=oracle F) :
    Binary.value (decode (FromTriple.encode F) xs).val=satCount F ∧
    (decode (FromTriple.encode F) xs).time≤cap (n F) ∧
    (decode (FromTriple.encode F) xs).val.length≤2*n F+1 := by
  obtain ⟨a,b,c⟩ := Binary.block_ok ((2*n F+1)*n F) (2*n F+1) xs
  rw [h,←bit_slice] at a
  have u : (FromTriple.encode F).atoms.length=n F := rfl
  dsimp only [decode,cap]
  rw [(Input.size_ok _).1,(Input.size_ok _).2,u]
  exact ⟨a,by omega,c⟩

theorem postprocess :
    (tape F).length=FromTriple.vertices (n F) (m F) ∧
    Binary.value (tape F)=oracle F ∧
    Binary.value (decode (FromTriple.encode F) (tape F)).val=satCount F ∧
    (decode (FromTriple.encode F) (tape F)).time≤cap (n F) ∧
    (decode (FromTriple.encode F) (tape F)).val.length≤2*n F+1 :=
  ⟨(tape_ok F).1,(tape_ok F).2,decode_ok F _ (tape_ok F).2⟩

#print axioms graph_bound
#print axioms oracle_bound
#print axioms decode_ok
#print axioms postprocess
end MDBudget.Answer
