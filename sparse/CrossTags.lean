-- 同时索引箱段与箱内的二进制区间。每条边最多需要两个对数长度的表。
import sparse.CrossDrain
import sparse.RatedChain
namespace RatedLine.Cross
open TimedDrain BinaryPrefix
variable {k L b i j c t m h x y u v a z r p q lo hi : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest} {T : Table}

def origin (s : Strip k L b) (i : Nat) := s.wall i-1

def innerTable (h a x : Nat) :=
  table (fun v => a+((x-a)/2^v+1)*2^v) h

def both (h : Nat) (s : Strip k L b) (q x : Nat) :=
  shortTable h s q ++ innerTable h (origin s q) x

def Dense (t : Table) (s : Strip k L b) (h : Nat) :=
  ∀ x i, Region s i x → t x = both h s i x

theorem both_size (h : Nat) (s : Strip k L b) (q x : Nat) :
    (both h s q x).length = 2*h+3 := by
  rw [both,List.length_append,shortLen,innerTable,size];omega

theorem dense_table (g : System m k L b) (h : Nat) :
    ∃ t : Table, (∀ x, (t x).length≤2*h+3) ∧ ∀ a, a<m → Dense t (g.line a) h := by
  let _ := Classical.propDecidable
  let t := fun x => if e : ∃ p, Member g x p then
    both h (g.line e.choose.1) e.choose.2 x else []
  refine ⟨t,?_,?_⟩
  · intro x
    dsimp only [t]
    split <;> simp [both_size]
  intro a ha x i r
  have e : ∃ p, Member g x p := ⟨(a,i),ha,r⟩
  have k : Member g x (e.choose.1,e.choose.2) := e.choose_spec
  have q := one_line g k (show Member g x (a,i) from ⟨ha,r⟩)
  have w : Region (g.line e.choose.1) e.choose.2 x := k.2
  rw [q] at w
  have a' := unique_region w r
  dsimp only [t];rw [dif_pos e,q,a']

theorem member_append (x : Nat) (l r : List Nat) :
    x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem dense_wall (tags : Dense T s h) (block : Block h x y) (yk : y≤k) :
    ∀ p, s.wall x≤p → p<s.wall y → s.wall y ∈ T p := by
  have g := gap block
  intro p openX endY
  obtain ⟨q,xq,qy,w⟩ := locate s (by omega) openX endY yk
  rw [tags p q w,both,member_append]
  obtain ⟨v,vh,u,_,ex,ey⟩ := block
  left
  rw [ey]
  exact shortMem vh (by omega) (by omega)

theorem dense_first (tags : Dense T s h) (hk : 1≤k) :
    ∀ p, s.first≤p → p<s.wall 1 → s.wall 1 ∈ T p := by
  intro p low high
  have q : Region s 0 p := ⟨hk,Nat.le_trans s.firstOK.1 low,high⟩
  rw [tags _ _ q,both,member_append]
  left
  exact shortMem (v:=0) (u:=0) (Nat.zero_le h) (by decide) (by decide)

theorem origin_ok (s : Strip k L b) (ik : i<k) : origin s i + 1 = s.wall i := by
  have a := s.weak (Nat.zero_le i) (Nat.le_of_lt ik)
  rw [s.head] at a
  unfold origin;omega

theorem dense_local (tags : Dense T s h) (ik : i<k) (block : Block h x y)
    (inside : origin s i+y ≤ s.wall (i+1)) :
    ∀ p, origin s i+x≤p → p<origin s i+y → origin s i+y ∈ T p := by
  intro p low high
  have g := gap block
  have ep := origin_ok s ik
  have q : Region s i p := ⟨ik,by omega, by omega⟩
  rw [tags _ _ q,both,member_append]
  right
  obtain ⟨v,vh,u,_,ex,ey⟩ := block
  have pos : 0<2^v := Nat.pow_pos (by omega)
  have a := (Nat.le_div_iff_mul_le pos).mpr (show u*2^v≤p-origin s i by omega)
  have z := (Nat.div_lt_iff_lt_mul pos).mpr (show p-origin s i<(u+1)*2^v by omega)
  have eq : (p-origin s i)/2^v=u := by omega
  have here := contains h (fun v => origin s i + ((p-origin s i)/2^v+1)*2^v) v vh
  dsimp only at here
  rw [eq] at here
  rw [ey];exact here

#print axioms dense_local
#print axioms dense_table
end RatedLine.Cross
