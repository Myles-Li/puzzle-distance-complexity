-- SPDX-License-Identifier: MIT
-- 任一错位格在每条解中必经。两条解以此格为空位时，状态距离至少是该格到目标角距离的两倍。
import TileBarrier
namespace TileNet.Separation
open TileCharge Physical PuzzleLogic
variable {n : Nat} {β p r z : Pos n} {A B C : Board n} {w u : List (Pos n)}

theorem split_visit (h : Walk β A p w B r) (mem : z∈p::w) :
    ∃ s t D, w=s++t ∧ Walk β A p s D z ∧ Walk β D z t B r := by
  induction h with
  | stop hole =>
    simp at mem
    subst z
    exact ⟨[],[],_,rfl,.stop hole,.stop hole⟩
  | @step A B p q y qs hole edge next ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst z
      exact ⟨[],_,_,rfl,.stop hole,.step hole edge next⟩
    obtain ⟨s,t,D,eq,l,r⟩ := ih later
    exact ⟨q::s,t,D,by rw [eq]; rfl,.step hole edge l,r⟩

theorem mid_of_wrong (h : Walk β A β w id β) (wrong : A z≠z) :
    ∃ B, Mid β A w B z := by
  have ne : z≠β := by
    intro e
    subst z
    exact wrong (walkStarts h)
  obtain ⟨s,t,B,eq,left,right⟩ := split_visit h (h.changed (Ne.symm wrong))
  have ns : s≠[] := by intro e; subst s; cases left; contradiction
  have nt : t≠[] := by intro e; subst t; cases right; contradiction
  exact ⟨B,s,t,ns,nt,eq,left,right⟩

def At (β : Pos n) (A : Board n) (w : List (Pos n)) (B : Board n) (p : Pos n) :=
  ∃ s t, w=s++t ∧ Walk β A β s B p ∧ Walk β B p t id β

theorem on_path (h : At β A w B p) :
    p=β ∨ Mid β A w B p := by
  obtain ⟨s,t,eq,l,r⟩ := h
  by_cases a : s=[]
  · subst s; cases l; exact .inl rfl
  by_cases b : t=[]
  · subst t; cases r; exact .inl rfl
  exact .inr ⟨s,t,a,b,eq,l,r⟩

def Through (β : Pos n) (B : Board n) (p : Pos n) (C : Board n) (q : Pos n) :=
  ∀ path, Walk β B p path C q →
    β∈p::path ∧ MD (emb p) (emb β)+MD (emb β) (emb q)≤path.length

theorem all_crossings {H : Prop} (cert : Frame.Witness β A w H)
    (good : (ordinary β).valid A u) (short : u.length<w.length)
    (left : At β A w B p) (right : At β A u C r) : Through β B p C r := by
  intro path walk
  have hit : β∈p::path := by
    rcases on_path left with e|l
    · simp [e]
    rcases on_path right with e|h
    · rw [← e]; exact walk.last
    exact ((barrier cert good short l h).2.2.2 path walk).1
  exact ⟨hit,via walk β hit⟩

theorem same_blank {H : Prop} (cert : Frame.Witness β A w H)
    (good : (ordinary β).valid A u) (short : u.length<w.length) (wrong : A z≠z) :
    ∃ B C, Mid β A w B z ∧ Mid β A u C z ∧
      ∀ path, Walk β B z path C z → 2*MD (emb β) (emb z) ≤ path.length := by
  obtain ⟨B,l⟩ := mid_of_wrong ((move_iff cert.blank w).mp cert.solution) wrong
  obtain ⟨C,h⟩ := mid_of_wrong ((move_iff cert.blank u).mp good) wrong
  refine ⟨B,C,l,h,?_⟩
  intro path walk
  have len := ((barrier cert good short l h).2.2.2 path walk).2.2
  unfold MD at *
  omega

#print axioms mid_of_wrong
#print axioms all_crossings
#print axioms same_blank
end TileNet.Separation
