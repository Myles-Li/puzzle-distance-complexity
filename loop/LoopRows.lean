-- 图端的行坐标、行副本与每行对应的顶点。使用 Lean 4.8.0 自带 Init。
import LoopGraph
namespace LoopLock

def marks (b : Nat) : Nat → List Int
  | 0 => []
  | k+1 => (3*(b : Int)) :: marks (b+1) k

theorem marks_size (b k : Nat) : (marks b k).length=k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [marks,ih]

theorem marks_mem {b k : Nat} {r : Int} :
    r ∈ marks b k ↔ ∃ j : Nat, b ≤ j ∧ j < b+k ∧ r=3*(j : Int) := by
  induction k generalizing b with
  | zero => simp [marks]; omega
  | succ k ih =>
    rw [marks,List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,hl,hu,e⟩)
      · exact ⟨b,by omega,by omega,h⟩
      · exact ⟨j,by omega,by omega,e⟩
    · rintro ⟨j,hl,hu,e⟩
      by_cases eq : j=b
      · left; omega
      · exact Or.inr ⟨j,by omega,by omega,e⟩

theorem marks_diff (b k : Nat) : distinct (marks b k) := by
  induction k generalizing b with
  | zero => exact True.intro
  | succ k ih =>
    rw [marks,distinct]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨j,hl,_,e⟩ := marks_mem.mp h
    omega

theorem marks_split (b k l : Nat) :
    marks b (k+l) = marks b k ++ marks (b+k) l := by
  induction k generalizing b with
  | zero => simp [marks]
  | succ k ih =>
    rw [Nat.succ_add,marks,marks,ih]
    rw [show b+1+k=b+(k+1) by omega]
    rfl

-- 一份 Bundle 表示把行表按给定的顶点序分块，各块恰含 cap 行。
inductive Bundle (cap : Nat) (own : Int → Int) : List Int → List Int → Prop where
  | nil : Bundle cap own [] []
  | cons {v vs chunk tail} : chunk.length=cap → (∀ r, r ∈ chunk → own r = v) →
      Bundle cap own vs tail → Bundle cap own (v::vs) (chunk++tail)

theorem Bundle.substOwn {cap : Nat} {a b : Int → Int} {vs rows : List Int}
    (h : Bundle cap a vs rows) (eq : ∀ r, r ∈ rows → b r=a r) :
    Bundle cap b vs rows := by
  induction h with
  | nil => exact .nil
  | cons len fixed _ ih =>
    apply Bundle.cons len
    · intro r hr
      rw [eq r (mem_cat.mpr (Or.inl hr)),fixed _ hr]
    · exact ih (fun r hr => eq r (mem_cat.mpr (Or.inr hr)))

theorem Bundle.mem {cap : Nat} {a : Int → Int} {vs rows : List Int}
    (h : Bundle cap a vs rows) : ∀ r, r ∈ rows → a r ∈ vs := by
  induction h with
  | nil => simp
  | cons _ fixed _ ih =>
    intro r hr
    rcases mem_cat.mp hr with hc|ht
    · exact List.mem_cons.mpr (Or.inl (fixed _ hc))
    · exact List.mem_cons.mpr (Or.inr (ih _ ht))

def owners (b cap : Nat) : List Int → Int → Int
  | [] => fun _ => 0
  | v::vs => fun r => if r ∈ marks b cap then v else owners (b+cap) cap vs r

theorem actual_bundle (b cap : Nat) (vs : List Int) :
    Bundle cap (owners b cap vs) vs (marks b (vs.length*cap)) := by
  induction vs generalizing b with
  | nil => simp [marks]; exact .nil
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,marks_split]
    apply Bundle.cons (marks_size _ _)
    · intro r hr
      simp [owners,hr]
    · apply (ih (b+cap)).substOwn
      intro r hr
      have ne : r ∉ marks b cap := by
        have d := marks_diff b (cap+vs.length*cap)
        rw [marks_split,distinct_cat] at d
        exact fun h => d.2.2 _ h hr
      simp [owners,ne]

-- 标准单位步使用半径 1。每副本只占三行。
theorem marks_layout {n : Int} {k : Nat} (hn : 3*(k : Int)+1 ≤ n)
    (ss : List Slot) (own : Int → Int) :
    Layout n 1 (marks 0 k) (indices ss.length) (fun r => vec n ss (own r)) := by
  refine ⟨by decide,?_,fun _ _ => vec_binary _ _ _,?_,?_⟩
  · intro r hr
    obtain ⟨j,_,h,e⟩ := marks_mem.mp hr
    omega
  · intro r _ c ha
    exact vec_off (by omega) ss (own r) c ha
  · intro r s hr hs ne e hl hu eq
    obtain ⟨i,_,hi,ri⟩ := marks_mem.mp hr
    obtain ⟨j,_,hj,sj⟩ := marks_mem.mp hs
    have t := mod_small eq (by omega) (by omega)
    omega

#print axioms marks_layout
#print axioms actual_bundle
end LoopLock
