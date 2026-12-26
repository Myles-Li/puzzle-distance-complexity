-- 无向 Hamilton 路两个端点的固定化。仅给定原图、指定两点、两个新标签和局部度条件。
import LoopMultiplicity
namespace LoopLock.Counting
open LoopLock.Normal LoopLock.Sharp LoopLock.Compare

variable {vs xs ys pi : List Int} {es : List Slot} {p q a b : Int}

theorem edge_in {k : Nat} (g : Graph vs es k) (e : adjacent es p q) :
    p∈vs ∧ q∈vs := by
  rcases e with t|t
  · exact ⟨(g.endpoints _ t).1,(g.endpoints _ t).2.1⟩
  · exact ⟨(g.endpoints _ t).2.1,(g.endpoints _ t).1⟩

theorem degree_missing (out : p ∉ vs) (ends : ∀ s, s∈es → s.1∈vs ∧ s.2∈vs) :
    degree es p=0 := by
  unfold degree
  induction es with
  | nil => rfl
  | cons s es ih =>
    have m := ends s (List.mem_cons_self _ _)
    have l : p ≠ s.1 := fun e => out (e.symm ▸ m.1)
    have r : p ≠ s.2 := fun e => out (e.symm ▸ m.2)
    rw [isum,ih (fun _ t => ends _ (List.mem_cons.mpr (Or.inr t)))]
    simp [bit,l,r]

theorem attach (g : Graph vs es 3) (m : a∈vs) (out : p∉vs) (h : degree es a≤2) :
    Graph (p::vs) ((p,a)::es) 3 := by
  have ne : p≠a := fun e => out (e.symm ▸ m)
  refine ⟨by decide,⟨out,g.points⟩,?_,⟨fun e => out (edge_in g e).1,g.simple⟩,?_⟩
  · intro s t
    rcases List.mem_cons.mp t with e|e
    · subst s
      exact ⟨List.mem_cons_self _ _,List.mem_cons.mpr (Or.inr m),ne⟩
    · have z := g.endpoints _ e
      exact ⟨List.mem_cons.mpr (Or.inr z.1),List.mem_cons.mpr (Or.inr z.2.1),z.2.2⟩
  · intro i t
    change bit i (p,a)+degree es i ≤ _
    by_cases e : i=p
    · subst i
      rw [degree_missing out (fun s m => ⟨(g.endpoints _ m).1,(g.endpoints _ m).2.1⟩)]
      simp [bit]
    · by_cases z : i=a
      · subst i; simp [bit]; omega
      · have j := g.degree_bound i ((List.mem_cons.mp t).resolve_left e)
        simpa [bit,e,z] using j

structure Ends (vs : List Int) (es : List Slot) (a b p q : Int) : Prop where
  base : Graph vs es 3
  left : a∈vs
  right : b∈vs
  different : a≠b
  low : degree es a≤2
  high : degree es b≤2
  fresh : p∉vs
  other : q∉vs
  apart : p≠q

def aug (es : List Slot) (a b p q : Int) := (p,a)::(q,b)::es

theorem Ends.graph (d : Ends vs es a b p q) : Graph (p::q::vs) (aug es a b p q) 3 := by
  have f := attach d.base d.right d.other d.high
  have e : a≠q := fun e => d.other (e ▸ d.left)
  have u : degree ((q,b)::es) a≤2 := by
    change bit a (q,b)+degree es a≤2
    simpa [bit,e,d.different] using d.low
  exact attach f (List.mem_cons.mpr (Or.inr d.left))
    (fun m => (List.mem_cons.mp m).elim d.apart d.fresh) u

theorem Ends.board (d : Ends vs es a b p q) : Graph (p::q::vs) (aug es a b p q) 4 := by
  have g := d.graph
  refine ⟨by decide,g.points,g.endpoints,g.simple,?_⟩
  exact fun i m => Int.le_trans (g.degree_bound i m) (by decide)

theorem Ends.slots (d : Ends vs es a b p q) : Private (p::q::vs) (aug es a b p q) 4 := by
  intro i m
  exact private_mem m (Int.lt_of_le_of_lt (d.graph.degree_bound i m) (by decide))

theorem augmented (es : List Slot) (a b p q i j : Int) :
    adjacent (aug es a b p q) i j ↔
    (i=p ∧ j=a) ∨ (i=a ∧ j=p) ∨ (i=q ∧ j=b) ∨ (i=b ∧ j=q) ∨ adjacent es i j := by
  simp only [adjacent,aug,List.mem_cons,Prod.mk.injEq]
  constructor
  · rintro ((e|e|e)|(e|e|e))
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))
    · exact Or.inr (Or.inl (And.symm e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (And.symm e))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e))))
  · rintro (e|e|e|e|e|e)
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inl (And.symm e))
    · exact Or.inl (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inl (And.symm e)))
    · exact Or.inl (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inr e))

theorem Ends.only_left (d : Ends vs es a b p q) (i : Int) :
    adjacent (aug es a b p q) p i ↔ i=a := by
  rw [augmented]
  have x : p≠a := fun e => d.fresh (e.symm ▸ d.left)
  have y : p≠b := fun e => d.fresh (e.symm ▸ d.right)
  have z : ¬adjacent es p i := fun m => d.fresh (edge_in d.base m).1
  simp [x,y,d.apart,z]

theorem Ends.only_right (d : Ends vs es a b p q) (i : Int) :
    adjacent (aug es a b p q) q i ↔ i=b := by
  rw [augmented]
  have x : q≠a := fun e => d.other (e.symm ▸ d.left)
  have y : q≠b := fun e => d.other (e.symm ▸ d.right)
  have z : ¬adjacent es q i := fun m => d.other (edge_in d.base m).1
  simp [x,y,Ne.symm d.apart,z]

theorem Ends.old (d : Ends vs es a b p q) (i j : Int) (l : i ∈ vs) (r : j ∈ vs) :
    adjacent (aug es a b p q) i j ↔ adjacent es i j := by
  rw [augmented]
  have e : i≠p := fun h => d.fresh (h ▸ l)
  have f : i≠q := fun h => d.other (h ▸ l)
  have g : j≠p := fun h => d.fresh (h ▸ r)
  have h : j≠q := fun h => d.other (h ▸ r)
  simp [e,f,g,h]

#print axioms Ends.board
#print axioms Ends.slots
end LoopLock.Counting
