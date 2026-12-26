-- 在纯竖步段内把指定列的所有步推到一端。保持长度、合法性和实际作用。
import LoopForbidden
namespace LoopLock.Sharp
open Step

def inCol (c : Int) : Step → Bool
  | H _ _ => false
  | V i _ => decide (i=c)

def marked (c : Int) (w : Word) := w.filter (inCol c)
def others (c : Int) (w : Word) := w.filter (fun s => !(inCol c s))

def promote (c : Int) (first : Bool) (w : Word) :=
  if first then marked c w ++ others c w else others c w ++ marked c w

theorem marked_step {c : Int} {s : Step} {w : Word} (m : s ∈ marked c w) :
    ∃ d, s=V c d := by
  have h := (List.mem_filter.mp m).2
  cases s with
  | H => cases h
  | V i d =>
    simp [inCol] at h
    subst i; exact ⟨d,rfl⟩

theorem promote_sub {c : Int} {d : Bool} {s : Step} {w : Word} (h : s ∈ promote c d w) :
    s ∈ w := by
  rw [promote] at h
  split at h <;> rcases mem_cat.mp h with a|a <;> exact (List.mem_filter.mp a).1

theorem promote_size (c : Int) (d : Bool) (w : Word) :
    (promote c d w).length=w.length := by
  have t : (marked c w).length+(others c w).length=w.length := by
    unfold marked others
    induction w with
    | nil => rfl
    | cons s w ih =>
      cases h : inCol c s <;> simp [List.filter_cons,h] <;> omega
  rw [promote]
  split <;> rw [List.length_append] <;> omega

theorem promote_vy (n i c : Int) (d : Bool) (w : Word) :
    vy n i (promote c d w)=vy n i w := by
  have t : vy n i (marked c w)+vy n i (others c w)=vy n i w := by
    unfold marked others
    induction w with
    | nil => rfl
    | cons s w ih =>
      cases h : inCol c s <;> simp [List.filter_cons,h,vy] <;> omega
  rw [promote]
  split <;> rw [vy_append] <;> omega

theorem vertical_run {w : Word} (h : ∀ i d, H i d ∉ w) (n : Int) (p : Cell) :
    run n p w=(p.1+vy n p.2 w,p.2) := by
  induction w generalizing p with
  | nil => simp [run,vy]
  | cons s w ih =>
    cases s with
    | H i d => exact False.elim (h i d (List.mem_cons_self _ _))
    | V j d =>
      have t := ih (fun i d m => h i d (List.mem_cons.mpr (Or.inr m)))
      rw [run,t]
      by_cases e : p.2%n=j%n <;> simp [act,vy,dy,e,Int.add_assoc]

theorem promote_run {w : Word} (h : ∀ i d, H i d ∉ w) (n c : Int) (d : Bool) (p : Cell) :
    run n p (promote c d w)=run n p w := by
  have u : ∀ i b, H i b ∉ promote c d w := fun i b m => h i b (promote_sub m)
  rw [vertical_run u,vertical_run h,promote_vy]

theorem promote_legal {w : Word} {n : Int} (h : Legal n w) (c : Int) (d : Bool) :
    Legal n (promote c d w) :=
  ⟨fun _ _ m => h.row _ _ (promote_sub m),fun _ _ m => h.col _ _ (promote_sub m)⟩

theorem marked_ne {w : Word} {n c : Int} (leg : Legal n w) (hc : 0≤c ∧ c<n)
    (e : vy n c w≠0) : marked c w ≠ [] := by
  intro none
  apply e
  have h : ∀ s, s ∈ w → dy n c s=0 := by
    intro s m
    cases s with
    | H => rfl
    | V i d =>
      have ne : c%n≠i%n := by
        intro eq
        have u := canonical_eq hc (leg.col i d m) eq
        subst i
        have a : V c d ∈ marked c w := List.mem_filter.mpr ⟨m,by simp [inCol]⟩
        rw [none] at a; simp at a
      simp [dy,ne]
  clear leg none e
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [vy,h _ (List.mem_cons_self _ _),Int.zero_add]
    exact ih (fun i m => h _ (List.mem_cons.mpr (Or.inr m)))

theorem promoted_first {w : Word} {n c : Int} (leg : Legal n w) (hc : 0≤c ∧ c<n)
    (e : vy n c w≠0) : ∃ d rest, promote c true w=V c d::rest := by
  have a := marked_ne leg hc e
  cases t : marked c w with
  | nil => contradiction
  | cons s ss =>
    obtain ⟨d,h⟩ := marked_step (c:=c) (w:=w)
      (show s ∈ marked c w by rw [t]; exact List.mem_cons_self _ _)
    subst s
    exact ⟨d,ss++others c w,by simp [promote,t]⟩

theorem promoted_last {w : Word} {n c : Int} (leg : Legal n w) (hc : 0≤c ∧ c<n)
    (e : vy n c w≠0) : ∃ d rest, promote c false w=rest++[V c d] := by
  have a := marked_ne leg hc e
  have existsEnd : ∀ xs : Word, xs≠[] → ∃ ys z, xs=ys++[z] := by
    intro xs ne
    induction xs with
    | nil => contradiction
    | cons i xs ih =>
      by_cases b : xs=[]
      · subst xs; exact ⟨[],i,rfl⟩
      · obtain ⟨ys,z,r⟩ := ih b
        exact ⟨i::ys,z,by rw [r]; rfl⟩
  obtain ⟨ys,z,t⟩ := existsEnd _ a
  have m : z ∈ marked c w := by rw [t]; exact mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
  obtain ⟨d,h⟩ := marked_step m
  subst z
  exact ⟨d,others c w++ys,by simp [promote,t,List.append_assoc]⟩

#print axioms promoted_first
#print axioms promoted_last
#print axioms promote_run
end LoopLock.Sharp
