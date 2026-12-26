-- 用公开的等边区域和位次编码生成两端键树。虚位次和未提议标签共用独立的虚键。
import sparse.RegionKey
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
    {q p : Cell}

def seatCell (k W G x : Nat) := if x<live k W G then (decode k W x).cell else (0,0)
theorem Full.seat_ok (z : Full k W G) (x : Nat) : inside k (seatCell k W G x) := by
  unfold seatCell
  split
  · rename_i u;exact (z.stub u).2.2.2
  exact ⟨z.kpos,z.kpos⟩
theorem Full.real (z : Full k W G) : grp k W G x<2*G ↔ x<live k W G := by
  rw [←z.stamp_lt,←z.grp_code];omega
theorem Full.group_ok (z : Full k W G) (x : Nat) : grp k W G x≤2*G := by
  by_cases e : x<live k W G
  · exact Nat.le_of_lt (z.real.mpr e)
  rw [grp,if_neg e];omega

structure Offers (k G : Nat) where
  group : Nat → Nat
  first : Nat → Cell
  last : Nat → Cell
  pin : Nat → Bool
  limit : ∀ x, group x≤2*G
  valid : ∀ x, inside k (first x) ∧ inside k (last x)

namespace Offers
variable (u : Offers k G) (z : Full k W G) (p : Pieces k h)

def spot (post : Bool) := if post then u.last else u.first
theorem home (post : Bool) (x : Nat) : inside k (u.spot post x) := by
  unfold spot;split
  · exact (u.valid x).2
  exact (u.valid x).1

def tree (M : Nat) (post : Bool) : Tree M h where
  label := fun i x => p.key G i (u.group x) (u.spot post x)
  seat := fun i x => p.key G i (grp k W G x) (seatCell k W G x)
  pin := u.pin
  nested := fun _ _ le jh _ _ _ _ eq =>
    p.inherit le jh (u.home _ _) (z.seat_ok _) (u.limit _) (z.group_ok _) eq

def grid (n b M : Nat) (post : Bool) : Grid (u.tree z p M post) where
  keys := fun i => p.extent G i+1
  range := fun _ ih _ _ => p.ok ih (u.home _ _) _ _
  slots := fun _ ih _ _ => p.ok ih (z.seat_ok _) _ _
  span := p.allowance b n

theorem linked (M : Nat) : Linked (u.tree z p M false) (u.tree z p M true) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · funext x
    dsimp only [tree]
    simp only [Pieces.key,p.root (u.home false x),p.root (u.home true x)]
  intro i j ij jh x y _ _ eq
  exact p.inherit ij jh (z.seat_ok x) (z.seat_ok y) (z.group_ok x) (z.group_ok y) eq

theorem rooted (M : Nat) : Rooted (u.tree z p M false) (u.tree z p M true) k W G :=
  ⟨fun x y _ _ eq => (p.equal_info (Nat.zero_le h) (z.seat_ok x) (z.seat_ok y)
    (z.group_ok x) (z.group_ok y) eq).1⟩

theorem hit (post : Bool) (ix : u.group x<2*G)
    (eq : (u.tree z p M post).label h x=(u.tree z p M post).seat h y) :
    y<live k W G ∧ u.group x=grp k W G y ∧ u.spot post x=(decode k W y).cell := by
  obtain ⟨g,t⟩ := p.equal_info (Nat.le_refl h) (u.home post x) (z.seat_ok y)
    (u.limit _) (z.group_ok _) eq
  have real := z.real.mp (g ▸ ix)
  have loc := t ix
  rw [p.bottom,p.bottom,seatCell,if_pos real] at loc
  exact ⟨real,g,loc⟩

#print axioms linked
#print axioms hit
end Offers
end Ticket
