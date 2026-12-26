-- 路径旋转所需的通用引理。入中出展开中的两个叶禁止其他点作 Hamilton 端点。
import LoopProper
import LoopTrack
namespace LoopLock.Sharp
open LoopLock.Network LoopLock.Network.Pin

variable {α : Type}

theorem get_last (xs : List α) (x : α) : (xs++[x]).get? xs.length=some x := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem leaf_excludes [DecidableEq α] {S : α → Prop} {arc : α → α → Bool}
    {s t : α} {full : List α} (e : Enumeration S full) (g : DNet S arc s t)
    {p : Pin α} (hp : S (owner p)) (ne : p≠I s) (nt : p≠O t) :
    NonEnd (nodes (expand full)) (compiled full arc) (code (expand full) p) := by
  intro pi ord h xs
  let label := code (expand full) p
  have L := line_of_order e.expandEnum (wire_sym arc) ord h
  obtain ⟨a,b,ha,hb,d,na,nb⟩ := g.two L (p:=p) hp ne nt
  have x := L.bound a ha
  have y := L.bound b hb
  have z := L.ne ha hb d
  unfold near at na nb
  have lo : 0 < code pi label := by
    dsimp only [label]
    omega
  have hi : code pi label+1 < (pi.length : Int) := by
    dsimp only [label]
    omega
  constructor
  · intro t
    subst pi
    simp [label,code,index] at lo
  · intro t
    subst pi
    have last := (index_at (distinct_uniq ord.diff) (get_last xs label)).2
    rw [code,last,List.length_append] at hi
    simp at hi; omega

theorem split_track {E : α → α → Bool} {x y z t : α} {xs ys : List α}
    (h : Track E x (xs++y::z::ys) t) :
    Track E x (xs++[y]) y ∧ Track E z ys t := by
  induction xs generalizing x with
  | nil => exact ⟨Track.one h.1,h.2.2⟩
  | cons i xs ih =>
    have e := ih h.2
    exact ⟨⟨h.1,e.1⟩,e.2⟩

theorem rotate_enum {S : α → Prop} {a b : List α} {c : α}
    (h : Enumeration S ((a++b)++[c])) :
    Enumeration S (b++(a++[c])) := by
  have d := uniq_cat.mp h.diff
  have e := uniq_cat.mp d.1
  constructor
  · rw [uniq_cat,uniq_cat]
    refine ⟨e.2.1,⟨e.1,d.2.1,fun i m => d.2.2 i (mem_cat.mpr (Or.inl m))⟩,?_⟩
    intro i m k
    rcases mem_cat.mp k with t|t
    · exact e.2.2 i t m
    · exact d.2.2 _ (mem_cat.mpr (Or.inr m)) t
  · intro i
    rw [←h.mem,mem_cat,mem_cat,mem_cat,mem_cat,or_assoc,or_left_comm]

theorem joined_two [DecidableEq α] {E : α → α → Bool} {x y z t : α}
    {xs ys full : List α} (u : Track E x xs z) (v : Track E y ys t)
    (sub : ∀ i, i ∈ ((x::xs)++(y::ys)) → i ∈ full) (none : E z y≠true) :
    pieces (compiled full E) (labels full ((x::xs)++(y::ys)))=2 := by
  have sa : ∀ i, i ∈ x::xs → i ∈ full := fun i h => sub i (mem_cat.mpr (Or.inl h))
  have sb : ∀ i, i ∈ y::ys → i ∈ full := fun i h => sub i (mem_cat.mpr (Or.inr h))
  have hx := sa _ (List.mem_cons_self _ _)
  have hy := sb _ (List.mem_cons_self _ _)
  have hz : z ∈ full := by
    clear none sub
    induction xs generalizing x with
    | nil => rw [Track] at u; exact u ▸ hx
    | cons i xs ih =>
      have rest := fun j m => sa j (List.mem_cons.mpr (Or.inr m))
      exact ih u.2 rest (rest _ (List.mem_cons_self _ _))
  have missing : ¬ adjacent (compiled full E) (code (expand full) (O z))
      (code (expand full) (I y)) := by
    intro a
    exact none (of_edge (x:=O z) (y:=I y) (xs:=expand full) (wire_sym E)
      (expand_mem.mpr hz) (expand_mem.mpr hy) a)
  rw [labels_cat]
  change 1+breaksFrom _ _ (_::_::(labels full xs++labels full (y::ys)))=2
  rw [breaksFrom,gap,if_pos (left_edge hx E),Nat.zero_add,
      breaksFrom,gap,if_pos (right_edge hx E),Nat.zero_add,u.breaks sa]
  change 1+breaksFrom _ _ (_::_::_::labels full ys)=2
  rw [breaksFrom,gap,if_neg missing,breaksFrom,gap,if_pos (left_edge hy E),
      breaksFrom,gap,if_pos (right_edge hy E),
      (breaks_zero _ _ _).mpr (v.chain_tail sb)]

#print axioms joined_two
#print axioms leaf_excludes
end LoopLock.Sharp
