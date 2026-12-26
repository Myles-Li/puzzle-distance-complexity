-- SPDX-License-Identifier: MIT
import RibbonFrame

/-! 给外框的有序枚举计算列号。只用列表，不把无冲突列号作为假设。 -/
namespace RibbonLayout.Frame
open DirectedTRVB ArcNet Ribbon Bosboom
variable {T U : Type} [DecidableEq T]

def pos (x : T) : List T → Nat
  | [] => 0
  | a::l => if a=x then 0 else pos x l + 1

def nextIn (x : T) : List T → Option T
  | [] => none
  | a::l => if a=x then l.head? else nextIn x l

def offsetOf (group : T → List U) (x : T) : List T → Nat
  | [] => 0
  | a::l => if a=x then 0 else (group a).length+offsetOf group x l

theorem cut {x : T} {l : List T} (h : x∈l) :
    ∃ l₁ l₂, l=l₁++x::l₂ :=
  ⟨(peel x l).1,(peel x l).2,(peel_ok h).symm⟩

theorem pos_lt {x : T} {l : List T} (h : x∈l) : pos x l<l.length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [pos,List.length_cons]
    split
    · omega
    rename_i ne
    exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne)))

theorem pos_inj {x y : T} {l : List T} (h : x∈l) (k : y∈l) (e : pos x l=pos y l) :
    x=y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases ux : a=x
    · by_cases uy : a=y
      · exact ux.symm.trans uy
      rw [pos,if_pos ux,pos,if_neg uy] at e
      omega
    by_cases uy : a=y
    · rw [pos,if_neg ux,pos,if_pos uy] at e
      omega
    simp [pos,ux,uy] at e
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ux))
      ((List.mem_cons.mp k).resolve_left (Ne.symm uy)) e

theorem pos_split {x : T} {l p q : List T} (ok : Apart l) (e : l=p++x::q) :
    pos x l=p.length ∧ nextIn x l=q.head? ∧ ∀ z, Ring.after l z x=Ring.first q z := by
  subst l
  induction p with
  | nil => simp [pos,nextIn,Ring.after]
  | cons a p ih =>
    have ax : a≠x := fun h => ok.1 (by simp [h,mem_plus])
    simpa [pos,nextIn,Ring.after,ax,Ne.symm ax] using ih ok.2

theorem offset_split {x : T} {l p q : List T} (group : T → List U)
    (ok : Apart l) (e : l=p++x::q) :
    offsetOf group x l=(gather group p).length := by
  subst l
  induction p with
  | nil => simp [offsetOf,gather]
  | cons a p ih =>
    have ax : a≠x := fun h => ok.1 (by simp [h,mem_plus])
    simp [offsetOf,gather,ax,ih ok.2]

theorem gathered (g : T → List U) (p q : List T) :
    gather g (p++q)=gather g p++gather g q := by
  induction p with
  | nil => simp [gather]
  | cons a p ih => simp [gather,ih]

theorem frameBoundOffset {x : T} {l : List T} (g : T → List U) (e : x∈l) :
    offsetOf g x l + (g x).length ≤ (gather g l).length := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases aX : a=x
    · simp [offsetOf,gather,aX]; omega
    have := ih ((List.mem_cons.mp e).resolve_left (Ne.symm aX))
    simp only [offsetOf,if_neg aX,gather,List.length_append]
    omega

theorem disjoint {x y : T} {l : List T} (g : T → List U) (h : x∈l) (k : y∈l)
    (ne : x≠y) :
    offsetOf g x l + (g x).length ≤ offsetOf g y l ∨
    offsetOf g y l + (g y).length ≤ offsetOf g x l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases ax : a=x
    · subst a; simp [offsetOf,ne]; omega
    by_cases ay : a=y
    · subst a; simp [offsetOf,Ne.symm ne]; omega
    have := ih ((List.mem_cons.mp h).resolve_left (Ne.symm ax))
      ((List.mem_cons.mp k).resolve_left (Ne.symm ay))
    simp only [offsetOf,if_neg ax,if_neg ay]
    omega

theorem lastEntry (p : List T) (e : p≠[]) : ∃ r x, p=r++[x] := by
  induction p with
  | nil => contradiction
  | cons x p ih =>
    by_cases h : p=[]
    · exact ⟨[],x,by rw [h]; rfl⟩
    obtain ⟨r,y,t⟩ := ih h
    exact ⟨x::r,y,by rw [t]; rfl⟩

theorem previous {l : List T} {x y : T} {p q : List T} (ok : Apart l)
    (e : l=p++x::y::q) (z : T) : Ring.after l z x=y :=
  (pos_split ok e).2.2 z

theorem inhabitedPositive {A C : Type} (f : FormulaCompile.CNF A C)
    (x : FormulaCompile.Atom A C) :
    ∃ z : Port (FormulaCompile.Row A C), FormulaCompile.positive f z.1 z.2=x := by
  rcases x with ((_ | t) | x | ⟨b,j,t⟩)
  · exact ⟨(.inl .a,.a),rfl⟩
  · cases t with
    | a => exact ⟨(.inl .a,.b),rfl⟩
    | b => exact ⟨(.inl .a,.c),rfl⟩
    | c => exact ⟨(.inl .b,.c),rfl⟩
  · rcases x with ⟨x,_|_⟩
    · exact ⟨(.inr (.inl x),.a),rfl⟩
    exact ⟨(.inr (.inl x),.b),rfl⟩
  cases b
  · exact ⟨(.inr (.inr (j,none)),t),rfl⟩
  exact ⟨(.inr (.inr (j,some t)),.c),rfl⟩

end RibbonLayout.Frame
