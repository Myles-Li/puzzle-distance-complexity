-- SPDX-License-Identifier: MIT
-- 把每个控制出口实现为一条可选边。固定边表等于禁用全部控制出口后的原三点展开。
import LoopQNames
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)

def off (q : Nat) := cut cs false (fun _ : Fin q => false)
def wires (b : Fin q → Bool) := compiled (whole cs q) (cut cs true b)
def chosenLinks (b : Fin q → Bool) := (ids q).map ((net cs q).link b)

theorem cut_more (b : Fin q → Bool) {u v : Node} (e : off cs q u v=true) :
    cut cs true b u v=true := by
  have p := (Bool.and_eq_true _ _).mp e
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨p.1,?_⟩
  cases u with
  | K j =>
    have d : permit cs false (fun _ : Fin q => false) (K j) v=true := p.2
    cases h : ownerAt cs q j <;> simp [permit,h] at d ⊢
  | _ => rfl

theorem cut_less (b : Fin q → Bool) {u v : Node} (e : cut cs true b u v=true) :
    off cs q u v=true ∨ ∃ i, u=K (key cs i) ∧ v=branch (key cs i) (b i) := by
  have p := (Bool.and_eq_true _ _).mp e
  cases u with
  | K j =>
    cases h : ownerAt cs q j with
    | none => left; simp [off,cut,permit,h,p.1]
    | some i =>
      have d := (ownerAt_eq cs i).mp h
      have t := p.2
      simp [permit,h] at t
      exact .inr ⟨i,by rw [d],by rw [d]; exact t⟩
  | _ => exact .inl e

theorem indirect {a d : Int} {E : Node → Node → Bool}
    (h : adjacent (compiled (whole cs q) E) a d) :
    ∃ x y, x∈team cs q ∧ y∈team cs q ∧ number cs q x=a ∧ number cs q y=d ∧
      wire E x y=true := by
  have u : a∈pool cs q ∧ d∈pool cs q := h.elim
    (fun z => ⟨(edge_ends z).1,(edge_ends z).2.1⟩)
    (fun z => ⟨(edge_ends z).2.1,(edge_ends z).1⟩)
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp u.1
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp u.2
  exact ⟨x,y,hx,hy,rfl,rfl,of_edge (wire_sym _) hx hy h⟩

theorem direct {x y : Pin Node} {E : Node → Node → Bool}
    (hx : x∈team cs q) (hy : y∈team cs q) (e : wire E x y=true) :
    adjacent (compiled (whole cs q) E) (number cs q x) (number cs q y) :=
  edge_of hx hy e (wire_ne e)

theorem link_mem (b : Fin q → Bool) (i : Fin q) :
    (pin cs i,dest cs i (b i)) ∈ chosenLinks cs b :=
  List.mem_map.mpr ⟨i,ids_all i,rfl⟩

theorem core_covered (b : Fin q → Bool) {u v : Int} (h : adjacent (coreEdges cs q) u v) :
    adjacent (wires cs b) u v := by
  obtain ⟨x,y,m,n,rfl,rfl,e⟩ := indirect cs (E:=off cs q) h
  apply direct cs m n
  cases x <;> cases y <;> first | exact e | exact cut_more cs b e

theorem link_covered (b : Fin q → Bool) (i : Fin q) :
    adjacent (wires cs b) (pin cs i) (dest cs i (b i)) := by
  apply direct cs (pin_live cs i) (dest_live cs i (b i))
  have a : arc (form cs q) (K (key cs i)) (branch (key cs i) (b i))=true := by
    cases b i <;> simp [arc,branch]
  change cut cs true b _ _=true
  simp [cut,a,permit,owner_key]

theorem disassemble (b : Fin q → Bool) {u v : Int} (h : adjacent (wires cs b) u v) :
    adjacent (coreEdges cs q) u v ∨ adjacent (chosenLinks cs b) u v := by
  obtain ⟨x,y,m,n,rfl,rfl,e⟩ := indirect cs (E:=cut cs true b) h
  have stop : wire (off cs q) x y=true → adjacent (coreEdges cs q) (number cs q x) (number cs q y) :=
    fun k => direct cs m n k
  cases x <;> cases y <;> try exact .inl (stop e)
  · rcases cut_less cs b e with a|⟨i,hp,hd⟩
    · exact .inl (stop a)
    rw [hp,hd]
    exact .inr (.inr (link_mem cs b i))
  rcases cut_less cs b e with a|⟨i,hp,hd⟩
  · exact .inl (stop a)
  rw [hp,hd]
  exact .inr (.inl (link_mem cs b i))

theorem cat_adj {s t : List Slot} {u v : Int} :
    adjacent (s++t) u v ↔ adjacent s u v ∨ adjacent t u v := by
  unfold adjacent
  rw [mem_cat,mem_cat,or_assoc,or_assoc]
  exact or_congr Iff.rfl or_left_comm

theorem adjacent_same (b : Fin q → Bool) (u v : Int) :
    adjacent ((net cs q).edges b) u v ↔ adjacent (wires cs b) u v := by
  change adjacent (coreEdges cs q ++ chosenLinks cs b) u v ↔ _
  rw [cat_adj]
  refine ⟨?_,disassemble cs b⟩
  rintro (h|h)
  · exact core_covered cs b h
  rcases h with h|h
  · obtain ⟨i,_,e⟩ := List.mem_map.mp h
    change (pin cs i,dest cs i (b i))=(u,v) at e
    cases e
    exact link_covered cs b i
  obtain ⟨i,_,e⟩ := List.mem_map.mp h
  change (pin cs i,dest cs i (b i))=(v,u) at e
  cases e
  exact Or.symm (link_covered cs b i)

end LoopLock.Quant
#print axioms LoopLock.Quant.adjacent_same

