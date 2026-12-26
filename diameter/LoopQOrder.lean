-- SPDX-License-Identifier: MIT
-- 将满足证书和控制位编译为具体的整数顶点序。程序本身无命题参数，正确性由下方定理给出。
import LoopQChoose
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three Port names numbered)
open SAT.Node Network.Pin
set_option maxHeartbeats 900000
variable {q : Nat}

def install (x : Fin q → Bool) (v : Int → Bool) (z : Int) : Bool :=
  if h : 0≤z ∧ z<(q : Int) then x ⟨z.toNat,(Int.toNat_lt h.1).mpr h.2⟩ else v z

theorem install_same {x : Fin q → Bool} {v : Int → Bool} (agree : ∀ i : Fin q, v i.val=x i) :
    install x v=v := by
  funext z
  rw [install]
  split
  · next h =>
    have e := Int.toNat_of_nonneg h.1
    exact (agree ⟨z.toNat,by omega⟩).symm.trans (congrArg v e)
  rfl

def hamiltonOrder (cs : Raw) (x : Fin q → Bool) (v : Int → Bool) : List Int :=
  let w := install x v
  let z := padded cs q
  labels (whole cs q) (ordered (form cs q) (answers z w) (choices z w))

theorem hamiltonOrder_ok (cs : Raw) (x : Fin q → Bool) (v : Int → Bool)
    (agree : ∀ i : Fin q, v i.val=x i) (sat : Valid cs v) :
    Order (net cs q).vs (hamiltonOrder cs x v) ∧
      path ((net cs q).edges x) (hamiltonOrder cs x v) := by
  have read := answers_read cs x agree
  have sol := choices_ok (padded cs q) ((valid_padded cs q v).mpr sat)
  have en := full_enum sol.1 sol.2
  have tr := q_through cs x read sol.1 (Nat.le_refl _)
  have base := whole_ok cs q
  unfold hamiltonOrder
  rw [install_same agree,ord_same,path_same]
  exact ⟨labels_order base en,tr.path (fun i hi => (base.mem i).mpr ((en.mem i).mp hi))⟩

theorem hamiltonOrder_one (cs : Raw) (x : Fin q → Bool) (v : Int → Bool)
    (agree : ∀ i : Fin q, v i.val=x i) (sat : Valid cs v) :
    Order (net cs q).vs (hamiltonOrder cs x v) ∧
      pieces ((net cs q).edges x) (hamiltonOrder cs x v)=1 := by
  have z := hamiltonOrder_ok cs x v agree sat
  exact ⟨z.1,(pieces_one _ _).mpr z.2⟩

theorem explicit_backup (cs : Raw) (x : Fin q → Bool) :
    Order (net cs q).vs (backupOrder cs x) ∧
      pieces ((net cs q).edges x) (backupOrder cs x)=2 :=
  backup cs x

end LoopLock.Quant
#print axioms LoopLock.Quant.hamiltonOrder
#print axioms LoopLock.Quant.backupOrder
#print axioms LoopLock.Quant.hamiltonOrder_ok
#print axioms LoopLock.Quant.hamiltonOrder_one
#print axioms LoopLock.Quant.explicit_backup

