-- 四层是后续尺寸的一个选择。这里对任意整除嵌套的等边方形层次建立键及误差定理。
import sparse.TicketRun
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
    {q p : Cell}

structure Pieces (k h : Nat) where
  row : Nat → Nat
  side : Nat → Nat
  square : ∀ i, i≤h → row i*side i=k
  size : ∀ i, i≤h → 0<side i
  first : side 0=k
  last : side h=1
  divide : ∀ i j, i≤j → j≤h → ∃ z, side i=z*side j

namespace Pieces
variable (f : Pieces k h)

def reduce (i : Nat) (q : Cell) := (q.1/f.side i,q.2/f.side i)
def area (i : Nat) := f.row i*f.row i
def extent (G i : Nat) := 2*G*f.area i
def key (G i x : Nat) (u : Cell) := if x<2*G then
  block (f.area i) x (coord (f.row i) (f.reduce i u)) else f.extent G i
def allowance (b n i : Nat) := if i=0 then 2*n else 2*(b*(f.side (i-1)))

theorem valid (ih : i≤h) (hq : inside k q) :
    inside (f.row i) (f.reduce i q) := by
  have a := f.square i ih
  exact ⟨(Nat.div_lt_iff_lt_mul (f.size i ih)).mpr (a.symm ▸ hq.1),
    (Nat.div_lt_iff_lt_mul (f.size i ih)).mpr (a.symm ▸ hq.2)⟩

theorem below (ih : i≤h) (hq : inside k q) (xg : x<2*G) :
    f.key G i x q<f.extent G i := by
  rw [key,if_pos xg]
  exact bgrow xg (coord_lt (f.valid ih hq))

theorem ok (ih : i≤h) (hq : inside k q) (G x : Nat) :
    f.key G i x q<f.extent G i+1 := by
  by_cases yes : x<2*G
  · exact Nat.lt_succ_of_lt (f.below ih hq yes)
  rw [key,if_neg yes];omega

theorem active (ih : i≤h) (hq : inside k q) (xp : x≤2*G) :
    f.key G i x q=f.extent G i ↔ x=2*G := by
  by_cases yes : x<2*G
  · have := f.below ih hq yes;omega
  rw [key,if_neg yes];omega

theorem equal_info (ih : i≤h) (hq : inside k q) (hp : inside k p)
    (xg : x≤2*G) (yg : y≤2*G)
    (eq : f.key G i x q=f.key G i y p) :
    x=y ∧ (x<2*G → f.reduce i q=f.reduce i p) := by
  by_cases a : x<2*G
  · have d : y<2*G := by
      by_cases dy : y=2*G
      · have u := (f.active ih hp yg).mpr dy
        have v := (f.active ih hq xg).mp (eq.trans u);omega
      omega
    rw [key,key,if_pos a,if_pos d] at eq
    obtain ⟨z,e⟩ := unpack (coord_lt (f.valid ih hq)) (coord_lt (f.valid ih hp)) eq
    exact ⟨z,fun _ => (coord_eq (f.valid ih hq)).symm.trans
      ((congrArg (Freight.square (f.row i)) e).trans (coord_eq (f.valid ih hp)))⟩
  have u := (f.active ih hq xg).mpr (by omega)
  have v := (f.active ih hp yg).mp (eq.symm.trans u)
  exact ⟨by omega,fun h => False.elim (a h)⟩

theorem upper (ij : i≤j) (jh : j≤h) (eq : f.reduce j q=f.reduce j p) :
    f.reduce i q=f.reduce i p := by
  obtain ⟨z,e⟩ := f.divide i j ij jh
  rw [Nat.mul_comm] at e
  simp only [reduce,Prod.mk.injEq] at eq ⊢
  rw [e,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
    ←Nat.div_div_eq_div_mul,eq.1,eq.2]
  exact ⟨rfl,rfl⟩

theorem inherit (ij : i≤j) (jh : j≤h) (hq : inside k q) (hp : inside k p)
    (xg : x≤2*G) (yg : y≤2*G)
    (eq : f.key G j x q=f.key G j y p) :
    f.key G i x q=f.key G i y p := by
  obtain ⟨rfl,e⟩ := f.equal_info jh hq hp xg yg eq
  unfold key
  split
  · rename_i u;rw [f.upper ij jh (e u)]
  rfl

theorem root (hq : inside k q) : f.reduce 0 q=(0,0) := by
  rw [reduce,f.first,Nat.div_eq_of_lt hq.1,Nat.div_eq_of_lt hq.2]
theorem bottom (q : Cell) : f.reduce h q=q := by simp [reduce,f.last]

#print axioms inherit
end Pieces
end Ticket
