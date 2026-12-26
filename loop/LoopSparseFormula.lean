-- 稀疏变量链和有向弧。第 k 个端口服务 site f i k 指定的实际子句。
import LoopSites
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

def live (f : Formula) : Node → Prop
  | K i => i≤f.vars
  | L i | U i => i<f.vars
  | G i j => i<f.vars ∧ j≤span f i
  | A i j | B i j => i<f.vars ∧ j<span f i
  | C j => j<f.clauses

def arc (f : Formula) : Node → Node → Bool
  | K i, L k | K i, U k => decide (i=k)
  | L i, K k | U i, K k => decide (k=i+1)
  | L i, G k j | G k j, L i => decide (i=k ∧ j=0)
  | U i, G k j | G k j, U i => decide (i=k ∧ j=span f i)
  | G i j, A k l | A k l, G i j => decide (i=k ∧ j=l)
  | G i j, B k l | B k l, G i j => decide (i=k ∧ j=l+1)
  | A i j, B k l | B k l, A i j => decide (i=k ∧ j=l)
  | A i j, C k | C k, B i j => decide (site f i j=k) && f.has i (site f i j) true
  | B i j, C k | C k, A i j => decide (site f i j=k) && f.has i (site f i j) false
  | _, _ => false

def lastK (f : Formula) : Node := K f.vars

theorem network (f : Formula) : DNet (live f) (arc f) (K 0) (lastK f) := by
  refine ⟨by simp [live],by simp [live,lastK],?_,?_⟩
  · intro x hx
    cases x <;> simp [arc] <;> omega
  · intro x hx
    cases x <;> simp [live,arc,lastK] at hx ⊢ <;> omega

def prior (i j : Nat) := if j=0 then L i else B i (j-1)
def later (f : Formula) (i j : Nat) := if j=span f i then U i else A i j

theorem guard_neighbor {f : Formula} {p : Node} {i j : Nat} (hp : live f p)
    (e : arc f (G i j) p=true ∨ arc f p (G i j)=true) :
    p=prior i j ∨ p=later f i j := by
  cases p <;> simp [live,arc] at hp e
  · left; simp [prior,e.1,e.2]
  · right; rw [later,←e.1,if_pos e.2]
  · right; rw [later,e.1,e.2,if_neg (by omega)]
  · left; simp [prior,show j≠0 by omega,e.1,e.2]

theorem A_neighbor {f : Formula} {p : Node} {i j : Nat}
    (e : arc f (A i j) p=true ∨ arc f p (A i j)=true) :
    p=G i j ∨ p=B i j ∨ p=C (site f i j) := by
  cases p <;> simp [arc] at e ⊢ <;> omega

theorem B_neighbor {f : Formula} {p : Node} {i j : Nat}
    (e : arc f (B i j) p=true ∨ arc f p (B i j)=true) :
    p=G i (j+1) ∨ p=A i j ∨ p=C (site f i j) := by
  cases p <;> simp [arc] at e ⊢ <;> omega

#print axioms network
#print axioms guard_neighbor
#print axioms A_neighbor
#print axioms B_neighbor
end LoopLock.Sparse
