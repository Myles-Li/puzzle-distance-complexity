-- CNF 输入以变量、子句数及正负出现矩阵表示。末尾增一松弛变量和一个单子句。
import LoopFlow
namespace LoopLock.SAT
open LoopLock Network

structure Formula where
  vars : Nat
  clauses : Nat
  has : Nat → Nat → Bool → Bool

def Sat (f : Formula) : Prop :=
  ∃ truth : Nat → Bool, ∀ j, j<f.clauses → ∃ i, i<f.vars ∧ f.has i j (truth i)=true

-- 旧子句加上正文字 t，额外单子句为 ¬t。
def lit (f : Formula) (i j : Nat) (d : Bool) : Bool :=
  if j=f.clauses then decide (i=f.vars ∧ d=false)
  else if i=f.vars then d else f.has i j d

def Satisfies (f : Formula) (truth : Nat → Bool) : Prop :=
  ∀ j, j≤f.clauses → ∃ i, i≤f.vars ∧ lit f i j (truth i)=true

theorem remove_slack {f : Formula} {truth : Nat → Bool} (h : Satisfies f truth) : Sat f := by
  obtain ⟨u,_,hu⟩ := h f.clauses (Nat.le_refl _)
  simp [lit] at hu
  have off : truth f.vars=false := hu.1 ▸ hu.2
  refine ⟨truth,?_⟩
  intro j hj
  obtain ⟨i,hi,t⟩ := h j (by omega)
  have ne : i≠f.vars := by
    intro e; subst i
    simp [lit,off,show j≠f.clauses by omega] at t
  exact ⟨i,by omega,by simpa [lit,show j≠f.clauses by omega,ne] using t⟩

theorem add_slack {f : Formula} (h : Sat f) : ∃ truth, Satisfies f truth := by
  obtain ⟨x,hx⟩ := h
  let y := fun i => if i=f.vars then false else x i
  refine ⟨y,?_⟩
  intro j hj
  by_cases e : j=f.clauses
  · subst j
    exact ⟨f.vars,Nat.le_refl _,by simp [lit,y]⟩
  · obtain ⟨i,hi,t⟩ := hx j (by omega)
    exact ⟨i,by omega,by simpa [lit,y,e,show i≠f.vars by omega] using t⟩

-- K 为连接点，L、U 为两端，G 为度二守卫，A、B 为文字端口，C 为子句。
inductive Node where
  | K (i : Nat)
  | L (i : Nat)
  | U (i : Nat)
  | G (i j : Nat)
  | A (i j : Nat)
  | B (i j : Nat)
  | C (j : Nat)
  deriving DecidableEq, Repr

open Node

def live (f : Formula) : Node → Prop
  | K i => i≤f.vars+1
  | L i | U i => i≤f.vars
  | G i j => i≤f.vars ∧ j≤f.clauses+1
  | A i j | B i j => i≤f.vars ∧ j≤f.clauses
  | C j => j≤f.clauses

def arc (f : Formula) : Node → Node → Bool
  | K i, L k | K i, U k => decide (i=k)
  | L i, K k | U i, K k => decide (k=i+1)
  | L i, G k j | G k j, L i => decide (i=k ∧ j=0)
  | U i, G k j | G k j, U i => decide (i=k ∧ j=f.clauses+1)
  | G i j, A k l | A k l, G i j => decide (i=k ∧ j=l)
  | G i j, B k l | B k l, G i j => decide (i=k ∧ j=l+1)
  | A i j, B k l | B k l, A i j => decide (i=k ∧ j=l)
  | A i j, C k | C k, B i j => decide (j=k) && lit f i j true
  | B i j, C k | C k, A i j => decide (j=k) && lit f i j false
  | _, _ => false

def lastK (f : Formula) : Node := K (f.vars+1)

theorem network (f : Formula) : DNet (live f) (arc f) (K 0) (lastK f) := by
  refine ⟨by simp [live],by simp [live,lastK],?_,?_⟩
  · intro x hx
    cases x <;> simp [arc] <;> omega
  · intro x hx
    cases x <;> simp [live,arc,lastK] at hx ⊢ <;> omega

def prior (i j : Nat) := if j=0 then L i else B i (j-1)
def later (f : Formula) (i j : Nat) := if j=f.clauses+1 then U i else A i j

theorem guard_neighbor {f : Formula} {p : Node} {i j : Nat} (hp : live f p)
    (e : arc f (G i j) p=true ∨ arc f p (G i j)=true) :
    p=prior i j ∨ p=later f i j := by
  cases p <;> simp [live,arc] at hp e
  · left; simp [prior,e.1,e.2]
  · right; simp [later,e.1,e.2]
  · right; rw [later,if_neg (by omega),e.1,e.2]
  · left; simp [prior,show j≠0 by omega,e.1,e.2]

theorem A_neighbor {f : Formula} {p : Node} {i j : Nat}
    (e : arc f (A i j) p=true ∨ arc f p (A i j)=true) :
    p=G i j ∨ p=B i j ∨ p=C j := by
  cases p <;> simp [arc] at e ⊢ <;> omega

theorem B_neighbor {f : Formula} {p : Node} {i j : Nat}
    (e : arc f (B i j) p=true ∨ arc f p (B i j)=true) :
    p=G i (j+1) ∨ p=A i j ∨ p=C j := by
  cases p <;> simp [arc] at e ⊢ <;> omega

#print axioms network
#print axioms guard_neighbor
#print axioms A_neighbor
#print axioms B_neighbor
end LoopLock.SAT
