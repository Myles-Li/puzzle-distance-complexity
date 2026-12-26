-- SPDX-License-Identifier: MIT
-- 四臂取外格。横跨线对准对侧子门，上下子门可各取独立的一列。
import Strips
import PortTable

namespace Upper
open TileCharge Physical Units Strip

structure Cross where
  f : Frame
  l : Int
  r : Int
  t : Int
  b : Int
  y : Int
  north : Int
  south : Int

namespace Cross

def Valid (a : Cross) :=
  a.l < a.north ∧ a.north < a.r ∧ a.l < a.south ∧ a.south < a.r ∧ a.t < a.y ∧ a.y < a.b

def net (a : Cross) : Net :=
  line (a.f.row a.y) a.l a.r ++
  (line (a.f.col a.north) a.t a.y ++ line (a.f.col a.south) a.y a.b)

def start (a : Cross) (fromRight : Bool) := a.f.pt (if fromRight then a.r else a.l) a.y
def across (a : Cross) (fromRight : Bool) := a.f.pt (if fromRight then a.l else a.r) a.y
def upper (a : Cross) := a.f.pt a.north a.t
def lower (a : Cross) := a.f.pt a.south a.b

variable {a : Cross} {P : Cell → Prop}

theorem count (h : a.Valid) : total Unit.boxes a.net = 0 ∧
    (total Unit.dots a.net : Int) = (a.r-a.l) + (a.b-a.t) - 3 := by
  unfold Valid at h
  obtain ⟨m₁,n₁⟩ := Strip.count (a.f.row a.y) (a := a.l) (b := a.r) (by omega)
  obtain ⟨m₂,n₂⟩ := Strip.count (a.f.col a.north) (a := a.t) (b := a.y) (by omega)
  obtain ⟨m₃,n₃⟩ := Strip.count (a.f.col a.south) (a := a.y) (b := a.b) (by omega)
  simp only [net,total_cat,m₁,m₂,m₃]
  refine ⟨trivial,?_⟩
  rw [Int.ofNat_add,Int.ofNat_add,n₁,n₂,n₃]
  omega

theorem packed (h : a.Valid) : Packed a.net := by
  unfold Valid at h
  have lr : a.l < a.r := by omega
  have ty : a.t < a.y := by omega
  have yb : a.y < a.b := by omega
  rw [net,pack_cat,pack_cat]
  refine ⟨Strip.packed (a.f.row_ok _) _ _,
    ⟨Strip.packed (a.f.col_ok _) _ _,Strip.packed (a.f.col_ok _) _ _,?_⟩,?_⟩
  · intro z z₁ z₂
    obtain ⟨i,_,lt,rfl⟩ := (has _ ty _).mp z₁
    obtain ⟨j,gt,_,same⟩ := (has _ yb _).mp z₂
    have e := a.f.inj same
    omega
  · intro z z₁ z₂
    obtain ⟨i,_,_,rfl⟩ := (has _ lr _).mp z₁
    cases has_cat.mp z₂ with
    | inl p =>
      obtain ⟨j,_,lt,same⟩ := (has _ ty _).mp p
      have e := a.f.inj same
      omega
    | inr p =>
      obtain ⟨j,gt,_,same⟩ := (has _ yb _).mp p
      have e := a.f.inj same
      omega

theorem bound (h : a.Valid) {z : Cell} (hz : Has a.net z) :
    ∃ x y, z = a.f.pt x y ∧ a.l < x ∧ x < a.r ∧ a.t < y ∧ y < a.b ∧
      (y = a.y ∨ x = a.north ∨ x = a.south) := by
  unfold Valid at h
  rw [net,has_cat,has_cat] at hz
  rcases hz with p | p | p
  · obtain ⟨i,l,r,rfl⟩ := (has _ (a := a.l) (b := a.r) (by omega) _).mp p
    exact ⟨i,a.y,rfl,l,r,by omega,by omega,.inl rfl⟩
  · obtain ⟨i,t,b,rfl⟩ := (has _ (a := a.t) (b := a.y) (by omega) _).mp p
    exact ⟨a.north,i,rfl,by omega,by omega,t,by omega,.inr (.inl rfl)⟩
  · obtain ⟨i,t,b,rfl⟩ := (has _ (a := a.y) (b := a.b) (by omega) _).mp p
    exact ⟨a.south,i,rfl,by omega,by omega,by omega,b,.inr (.inr rfl)⟩

theorem drive {right : Bool} (h : a.Valid) (cl : Closed a.net P)
    (p : P (a.start right)) : All P a.net ∧ Open P (a.across right) ∧
      Open P a.upper ∧ Open P a.lower := by
  unfold Valid at h
  have lr : a.l < a.r := by omega
  rw [net,closed_cat,closed_cat] at cl
  have main : All P (line (a.f.row a.y) a.l a.r) ∧ Open P (a.across right) := by
    cases right
    · exact go (a.f.row_ok _) lr cl.1 p
    · exact back (a.f.row_ok _) lr cl.1 p
  have at_top : P (a.f.pt a.north a.y) :=
    main.1 _ ((has _ lr _).mpr ⟨a.north,by omega,by omega,rfl⟩)
  have at_bottom : P (a.f.pt a.south a.y) :=
    main.1 _ ((has _ lr _).mpr ⟨a.south,by omega,by omega,rfl⟩)
  obtain ⟨top,enters⟩ := back (a.f.col_ok a.north) (by omega : a.t < a.y) cl.2.1 at_top
  obtain ⟨bot,leaves⟩ := go (a.f.col_ok a.south) (by omega : a.y < a.b) cl.2.2 at_bottom
  rw [net,all_cat,all_cat]
  exact ⟨⟨main.1,top,bot⟩,main.2,enters,leaves⟩

-- 三枚子门在各自面上的横截索引。父端面四个格均已在父管内。
structure Face where
  target : Int
  top : Int
  bottom : Int

def Face.ok (k : Face) :=
  0 ≤ k.target ∧ k.target ≤ 3 ∧ 0 ≤ k.top ∧ k.top ≤ 3 ∧ 0 ≤ k.bottom ∧ k.bottom ≤ 3

-- 直接使用下界侧的 Physical.Ports，包括四条独立非负退格量。
def atPorts (s : Ports) (D : Nat) (vertical : Bool) (k : Face) : Cross :=
  ⟨⟨s.origin,vertical⟩, 3-4*(D:Int)-(if vertical then s.dn else s.dw),
   4*(D:Int)+(if vertical then s.ds else s.de),
   3-4*(D:Int)-(if vertical then s.dw else s.dn),
   4*(D:Int)+(if vertical then s.de else s.ds), k.target,k.top,k.bottom⟩

theorem valid_ports (s : Ports) {D : Nat} (depth : 0 < D) (vertical : Bool)
    {k : Face} (good : k.ok) : (atPorts s D vertical k).Valid := by
  cases vertical <;> simp [atPorts,Valid,Face.ok] at * <;> omega

theorem fee (s : Ports) {D : Nat} (depth : 0 < D) (vertical : Bool)
    {k : Face} (good : k.ok) :
    total Unit.dots (atPorts s D vertical k).net = 16 * D - 9 + s.toll := by
  have e := (count (valid_ports s depth vertical good)).2
  cases vertical <;> simp [atPorts,Ports.toll] at * <;> omega

#print axioms drive
#print axioms packed
#print axioms fee

end Cross
end Upper
