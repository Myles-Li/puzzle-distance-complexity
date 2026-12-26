-- SPDX-License-Identifier: MIT
-- 从量词公式到按现格给出的两表。边长和验证预算都随文字表线性增长。
import SignedHamming
import LoopQNet
namespace LoopLock.Quant
open Tables Choice Family.Net

variable {cs : SAT.Raw} {q : Nat}

theorem triple_code (q : Nat) (h : SAT.Three cs) :
    Code (net cs q).wideSide (net cs q).K (Accept (q:=q) cs) (net cs q).wideBoard :=
  wideCode (G:=net cs q) (f:=Accept cs) (sound q h) (base_bound cs q) (ends_apart cs q)
    (fun x => hamilton_iff cs x)

theorem pair_code (q : Nat) (h : SAT.Three cs) :
    Code (net cs q).side (net cs q).K (Accept (q:=q) cs) (net cs q).board :=
  pairCode (G:=net cs q) (f:=Accept cs) (sound q h) (base_bound cs q)
    (fun x => hamilton_iff cs x)

def table (cs : SAT.Raw) (q : Nat) (x : Fin q → Bool) : Board :=
  Code.chart (net cs q).wideSide (net cs q).wideBoard x

theorem universal (q : Nat) (h : SAT.Three cs) :
    Worst (net cs q).wideSide (table cs q (Choice.off _)) (table cs q (Choice.on _)) (net cs q).K ↔
    ∀ x : Fin q → Bool, Accept cs x :=
  (triple_code q h).reduction ((triple_code q h).encode (Choice.off _)) ((triple_code q h).encode (Choice.on _))

theorem bounds (q : Nat) (h : SAT.Three cs) :
    let G := net cs q
    5≤G.wideSide ∧ G.wideSide%2=1 ∧ G.wideSide≤5184*((cs.length : Int)+q)+2161 ∧
    0≤G.K ∧ G.K+2<G.wideSide := by
  have s := sound q h
  have b := bound q h
  have c := wideSide_bound s
  refine ⟨c.1,?_,?_,budget_nonnegative s,wideCost_bound s⟩
  · unfold wideSide; omega
  omega

theorem metric (h : SAT.Three cs) (x y : Fin q → Bool) :
    ThreeWay.differences (net cs q).wideSide (table cs q x) (table cs q y)=
      3*ThreeWay.ham (ids q) x y :=
  wideHamming (G:=net cs q) (x:=x) (y:=y) (sound q h) (base_bound cs q) (ends_apart cs q)
    ((triple_code q h).encode x) ((triple_code q h).encode y)

theorem support (q : Nat) (h : SAT.Three cs) :
    ThreeWay.differences (net cs q).wideSide
      (table cs q (Choice.off _)) (table cs q (Choice.on _))=3*q := by
  have r := wideEndpoints (G:=net cs q) (sound q h) (base_bound cs q) (ends_apart cs q)
    ((triple_code q h).encode (Choice.off _)) ((triple_code q h).encode (Choice.on _))
  exact r.trans (congrArg (fun k => 3*k) (ids_len q))

#print axioms universal
#print axioms pair_code
#print axioms bounds
#print axioms metric
#print axioms support
end LoopLock.Quant

