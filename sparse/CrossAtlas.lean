-- 将每箱 R=D² 个自由坐标排成 D×D 方形，层次区域的键由一张方格表兼顾粗箱和微箱。
import sparse.CrossExecute
import sparse.RegionLedger
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Mesh cornerAt)

variable {C E : Cell}

def cube (D : Nat) (C : Cell) (x : Nat) :=
  (block D C.1 (x/D),block D C.2 (x%D))
def face (D : Nat) (C : Cell) := (C.1/D,C.2/D)
def stripe (D : Nat) (C : Cell) := block D (C.1%D) (C.2%D)

theorem cube_ok (sq : D*D=R) (a : inside k C) (u : x<R) :
    inside (k*D) (cube D C x) := by
  subst R
  have e := square_inside u
  exact ⟨bgrow a.1 e.1,bgrow a.2 e.2⟩

theorem cube_face (sq : D*D=R) (u : x<R) (C : Cell) :
    face D (cube D C x)=C := by
  subst R
  have e := square_inside u
  exact Prod.ext (bdiv e.1 _) (bdiv e.2 _)

theorem cube_stripe (sq : D*D=R) (u : x<R) (C : Cell) :
    stripe D (cube D C x)=x := by
  subst R
  have e := square_inside u
  have j : x/D<D := e.1
  have l : x%D<D := e.2
  simp only [stripe,cube,bmod j,bmod l,bmake]

theorem cube_of (dp : 0<D) (C : Cell) :
    cube D (face D C) (stripe D C)=C := by
  simp only [stripe,face,cube,bdiv (Nat.mod_lt C.2 dp),bmod (Nat.mod_lt C.2 dp),bmake]

theorem face_ok (dp : 0<D) (a : inside (k*D) C) : inside k (face D C) :=
  ⟨(Nat.div_lt_iff_lt_mul dp).mpr a.1,(Nat.div_lt_iff_lt_mul dp).mpr a.2⟩

structure Atlas (k D R G Z : Nat) where
  f : Cuts G Z
  g : Full k R G
  sq : D*D=R

def cubeAt (k D R i : Nat) := cube D (decode k R i).cell (decode k R i).serial

namespace Atlas
variable (z : Atlas k D R G Z)
theorem pos : 0<D := Nat.pos_of_mul_pos_left (z.sq.symm ▸ z.g.wpos : 0<D*D)
theorem stripe_ok (C : Cell) : stripe D C<R := by
  rw [←z.sq];exact bgrow (Nat.mod_lt _ z.pos) (Nat.mod_lt _ z.pos)

theorem raw (i : Nat) : (decode k R i).serial<R ∧ inside k (decode k R i).cell := by
  have p := Nat.mul_pos z.g.kpos z.g.kpos
  exact ⟨(Nat.div_lt_iff_lt_mul p).mpr (Nat.mod_lt _ z.g.linePos),
    square_inside (Nat.mod_lt _ p)⟩

theorem seat_ok (x : Nat) : inside (k*D) (cubeAt k D R x) :=
  cube_ok z.sq (z.raw x).2 (z.raw x).1
theorem real : group z.f k R x<2*Z ↔ x<live k R G := by
  rw [←date_live z.f,←group_code z.f z.g];omega
theorem group_ok (x : Nat) : group z.f k R x≤2*Z := by
  by_cases e : x<live k R G
  · exact Nat.le_of_lt (z.real.mpr e)
  rw [group,if_neg e];omega

variable (u : Offers (k*D) Z) (p : Pieces (k*D) h)
noncomputable def tree (M : Nat) (post : Bool) : Tree M h where
  label := fun i x => p.key Z i (u.group x) (u.spot post x)
  seat := fun i x => p.key Z i (group z.f k R x) (cubeAt k D R x)
  pin := u.pin
  nested := fun _ _ le jh _ _ _ _ eq =>
    p.inherit le jh (u.home _ _) (z.seat_ok _) (u.limit _) (z.group_ok _) eq

noncomputable def grid (n s M : Nat) (post : Bool) : Grid (z.tree u p M post) where
  keys := fun i => p.extent Z i+1
  range := fun _ ih _ _ => p.ok ih (u.home _ _) _ _
  slots := fun _ ih _ _ => p.ok ih (z.seat_ok _) _ _
  span := p.allowance (2*s*D) n

theorem linked (M : Nat) : Linked (z.tree u p M false) (z.tree u p M true) := by
  refine ⟨?_,rfl,rfl,?_⟩
  · funext x
    dsimp only [tree]
    simp only [Pieces.key,p.root (u.home false x),p.root (u.home true x)]
  intro i j ij jh x y _ _ eq
  exact p.inherit ij jh (z.seat_ok x) (z.seat_ok y) (z.group_ok x) (z.group_ok y) eq

theorem rooted (M : Nat) : Rooted z.f (z.tree u p M false) (z.tree u p M true) k R :=
  ⟨fun x y _ _ eq => (p.equal_info (Nat.zero_le h) (z.seat_ok x) (z.seat_ok y)
    (z.group_ok x) (z.group_ok y) eq).1⟩

theorem hit (post : Bool) (ix : u.group x<2*Z)
    (eq : (z.tree u p M post).label h x=(z.tree u p M post).seat h y) :
    y<live k R G ∧ u.group x=group z.f k R y ∧ u.spot post x=cubeAt k D R y := by
  obtain ⟨g,t⟩ := p.equal_info (Nat.le_refl h) (u.home post x) (z.seat_ok y)
    (u.limit _) (z.group_ok _) eq
  have real := z.real.mp (g ▸ ix)
  have loc := t ix
  rw [p.bottom,p.bottom] at loc
  exact ⟨real,g,loc⟩

#print axioms linked
#print axioms hit
end Atlas
end Ticket.Fold

