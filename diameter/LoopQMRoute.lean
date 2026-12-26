-- SPDX-License-Identifier: MIT
-- 从偏离码字、偏离中心层、靠近码字或原公式有证书四种入口产生实际点序。
import LoopQMHam
import LoopQOrder
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}
open ThreeWay (ham)

def plainOrder (cs : Raw) (y : Guard.Word (dim q d)) :=
  hamiltonOrder (wrap cs q d) y (freeWitness cs y)

def Good (cs : Raw) (y : Guard.Word (dim q d)) (pi : List Int) :=
  Order (net (wrap cs q d) (dim q d)).vs pi ∧
    path ((net (wrap cs q d) (dim q d)).edges y) pi

theorem plainOrder_ok (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) (a : ¬Matches y) :
    Good cs y (plainOrder cs y) := by
  have t := automatic cs hd y a
  exact hamiltonOrder_ok _ _ _ t.1 t.2

theorem away_order (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) (b : Bool)
    (far : ham (ids (dim q d)) y (fun _ => b)≠d*q) :
    Good cs y (plainOrder cs y) := by
  have t := easy_away cs hd y b far
  exact hamiltonOrder_ok _ _ _ t.1 t.2

theorem near_order (cs : Raw) (hd : 1≤d) (x : Guard.Word q) (y : Guard.Word (dim q d))
    (ne : pack d x≠y) (near : ham (ids (dim q d)) (pack d x) y<2*d) :
    Good cs y (plainOrder cs y) := by
  have t := easy_near cs hd x y ne near
  exact hamiltonOrder_ok _ _ _ t.1 t.2

def endpointOrder (cs : Raw) (q d : Nat) (b : Bool) :=
  plainOrder cs (fun _ : Fin (dim q d) => b)

theorem endpointOrder_ok (cs : Raw) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    Good cs (fun _ : Fin (dim q d) => b) (endpointOrder cs q d b) := by
  apply plainOrder_ok cs hd
  intro a
  have u := center_only hd a b
  rw [Guard.hamming_self] at u
  have e := dim_lb q hd
  omega

def codeOrder (cs : Raw) (d : Nat) (x : Guard.Word q) (v : Val) :=
  hamiltonOrder (wrap cs q d) (pack d x) (witness cs (pack d x) v)

theorem codeOrder_ok (cs : Raw) (hd : 1≤d) (x : Guard.Word q) (v : Val)
    (agr : ∀ i : Fin q, v i.val=x i) (sat : Valid cs v) :
    Good cs (pack d x) (codeOrder cs d x v) := by
  have w := witness_ok cs (pack d x) v hd (by rw [read_pack hd]; exact agr) (fun _ => sat)
  exact hamiltonOrder_ok _ _ _ w.1 w.2

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.plainOrder
#print axioms LoopLock.Quant.Middle.endpointOrder
#print axioms LoopLock.Quant.Middle.codeOrder
#print axioms LoopLock.Quant.Middle.plainOrder_ok
#print axioms LoopLock.Quant.Middle.away_order
#print axioms LoopLock.Quant.Middle.near_order
#print axioms LoopLock.Quant.Middle.endpointOrder_ok
#print axioms LoopLock.Quant.Middle.codeOrder_ok

