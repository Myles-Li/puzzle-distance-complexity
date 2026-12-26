-- SPDX-License-Identifier: MIT
import MacroPath
import RootInterface

/-!
角部主干 P 的两条阶梯。每个大格均取左上实格坐标。
d 为深度，n 为阶梯重复次数，L=d+4*n+16 为粗格尺度。
两臂在 (d,d) 唯一相遇，末端到达 (L+4,L) 和 (L,L+4)。
-/
namespace Upper.Stair
open TileCharge Physical Pipe

def mainSide (i : Bool) : Side := if i then .south else .east
def subSide (i : Bool) : Side := if i then .east else .south
def first (d : Int) (i : Bool) := coord i (d+4) d
def width (d : Int) (n : Nat) := d+4*(n:Int)+16
def exitPos (d : Int) (n : Nat) (i : Bool) := coord i (width d n+4) (width d n)

def stepX (a : Path) (i : Bool) (x y : Int) := a.move (coord i x y) (mainSide i)
def stepY (a : Path) (i : Bool) (x y : Int) := a.move (coord i x y) (subSide i)

def initial (d : Int) (i : Bool) :=
  stepX (stepX (stepX (.single (first d i)) i (d+8) d) i (d+12) d) i (d+16) d

def stairs (d : Int) (i : Bool) : Nat → Path
  | 0 => initial d i
  | n+1 => stepX (stepY (stairs d i n) i (width d n) (width d n-12))
      i (width d n+4) (width d n-12)

def arm (d : Int) (n : Nat) (i : Bool) :=
  let L := width d n
  let p := stepX (stairs d i n) i (L+4) (L-16)
  let q := stepY p i (L+4) (L-12)
  let r := stepY q i (L+4) (L-8)
  let t := stepY r i (L+4) (L-4)
  stepY t i (L+4) L

def withEast (d : Int) (n : Nat) : Mosaic :=
  .glue (.grid (d,d)) (arm d n false).mesh (d,d) (first d false) .east

def bend (d : Int) (n : Nat) : Mosaic :=
  .glue (withEast d n) (arm d n true).mesh (d,d) (first d true) .south

-- 只记录各大格原点所在的对角带与沿路的坐标偏序。
structure Band (d : Int) (i : Bool) (a : Path) (x y : Int) : Prop where
  valid : a.valid
  last : a.last = coord i x y
  start : a.origin (first d i)
  bound : ∀ p, a.origin p → d ≤ across i p ∧ across i p+4 ≤ along i p ∧
    along i p ≤ across i p+20 ∧ along i p ≤ x ∧ across i p ≤ y

variable {d x y X Y : Int} {i : Bool} {a : Path} {n : Nat}

theorem begin_band (d : Int) (i : Bool) :
    Band d i (.single (first d i)) (d+4) d := by
  refine ⟨trivial,rfl,rfl,?_⟩
  intro p hp
  change p = _ at hp
  subst p
  cases i <;> simp [first,coord,across,along] <;> omega

theorem Band.push (b : Band d i a x y) (same : Bool)
    (next : if same then X = x+4 ∧ Y = y else X = x ∧ Y = y+4)
    (lo : Y+4 ≤ X) (hi : X ≤ Y+20) :
    Band d i (a.move (coord i X Y) (if same then mainSide i else subSide i)) X Y := by
  obtain ⟨ok,last,start,bound⟩ := b
  have size := bound _ a.last_origin
  rw [last] at size
  refine ⟨⟨ok,?_,?_⟩,rfl,.inl start,?_⟩
  · rw [last]
    cases i <;> cases same <;> simp [mainSide,subSide,Side.Fits,coord] at next ⊢ <;> omega
  · rintro p ⟨q,hq,old⟩ new
    have le := bound _ hq
    cases i <;> cases same <;>
      simp [Big,along,across,coord] at next le old new <;> omega
  intro p hp
  rcases hp with h | eq
  · have old := bound p h
    split at next <;> omega
  subst p
  cases i <;> simp [along,across,coord] at size ⊢ <;> split at next <;> omega


theorem Band.nextX (b : Band d i a x y) (eq : X = x+4)
    (lo : y+4 ≤ X) (hi : X ≤ y+20) :
    Band d i (stepX a i X y) X y :=
  b.push true (by simp [eq]) lo hi

theorem Band.nextY (b : Band d i a x y) (eq : Y = y+4)
    (lo : Y+4 ≤ x) (hi : x ≤ Y+20) :
    Band d i (stepY a i x Y) x Y :=
  b.push false (by simp [eq]) lo hi

theorem initial_band (d : Int) (i : Bool) : Band d i (initial d i) (d+16) d := by
  have one := (begin_band d i).nextX (X := d+8) (by omega) (by omega) (by omega)
  have two := one.nextX (X := d+12) (by omega) (by omega) (by omega)
  exact two.nextX (X := d+16) (by omega) (by omega) (by omega)

theorem stairs_band (d : Int) (i : Bool) (n : Nat) :
    Band d i (stairs d i n) (width d n) (width d n-16) := by
  induction n with
  | zero => simpa [stairs,width] using initial_band d i
  | succ n ih =>
    have rise := ih.nextY (Y := width d n-12) (by omega) (by omega) (by omega)
    have right := rise.nextX (X := width d n+4) (by omega) (by omega) (by omega)
    rw [stairs,show width d (n+1) = width d n+4 by unfold width; omega,
      show width d n+4-16 = width d n-12 by omega]
    exact right

theorem arm_band (d : Int) (n : Nat) (i : Bool) :
    Band d i (arm d n i) (width d n+4) (width d n) := by
  let L := width d n
  have one := (stairs_band d i n).nextX (X := L+4) (by rfl) (by dsimp [L]; omega) (by dsimp [L]; omega)
  have two := one.nextY (Y := L-12) (by dsimp [L]; omega) (by omega) (by omega)
  have three := two.nextY (Y := L-8) (by omega) (by omega) (by omega)
  have four := three.nextY (Y := L-4) (by omega) (by omega) (by omega)
  exact four.nextY (Y := L) (by omega) (by omega) (by omega)

theorem arm_bound {p : Cell} (hp : (arm d n i).occ p) :
    d ≤ across i p ∧ across i p < along i p ∧ along i p ≤ across i p+23 ∧
      along i p ≤ width d n+7 ∧ across i p ≤ width d n+3 := by
  obtain ⟨q,hq,big⟩ := hp
  have loc := (arm_band d n i).bound _ hq
  cases i <;> simp [Big,across,along] at big loc ⊢ <;> omega

theorem arm_free (d : Int) (n : Nat) (i : Bool) :
    (arm d n i).mesh.Free (first d i) (mainSide i).opp ∧
    (arm d n i).mesh.Free (exitPos d n i) (mainSide i) := by
  have b := arm_band d n i
  constructor
  · apply Path.exposed b.valid b.start
    intro hit
    have loc := arm_bound hit
    obtain ⟨q,hq,big⟩ := hit
    have shape := b.bound _ hq
    cases i <;> simp [portNeighbor,mainSide,Side.opp,first,coord,across,along,Big] at big shape loc <;> omega
  have last : (arm d n i).last = exitPos d n i := b.last
  apply Path.exposed b.valid (last ▸ (arm d n i).last_origin)
  intro hit
  have loc := arm_bound hit
  cases i <;> simp [portNeighbor,mainSide,exitPos,coord,across,along] at loc <;> omega

#print axioms arm_band
#print axioms arm_bound
#print axioms arm_free


theorem begin_clear {p : Cell} (hp : (arm d n i).occ p) : d+4 ≤ along i p := by
  obtain ⟨q,hq,big⟩ := hp
  have loc := (arm_band d n i).bound _ hq
  cases i <;> simp [Big,along,across] at big loc ⊢ <;> omega

theorem bend_legal (d : Int) (n : Nat) : (bend d n).Legal := by
  have e := arm_band d n false
  have s := arm_band d n true
  have start : (withEast d n).Legal := by
    refine ⟨trivial,Path.legal e.valid,Mosaic.grid_free _ _,(arm_free d n false).1,?_,?_⟩
    · simp [Side.Fits,first,coord] <;> omega
    intro p h1 h2
    rw [Mosaic.grid_occ] at h1
    rw [Path.mesh_occ] at h2
    have fx := begin_clear h2
    simp [Big,along] at h1 fx
    omega
  refine ⟨start,Path.legal s.valid,?_,(arm_free d n true).1,?_,?_⟩
  · exact .inl ⟨Mosaic.grid_free _ _,.inr (by decide)⟩
  · simp [Side.Fits,first,coord] <;> omega
  intro p h1 h2
  rw [withEast,Mosaic.Occ,Mosaic.grid_occ,Path.mesh_occ] at h1
  rw [Path.mesh_occ] at h2
  rcases h1 with root | right
  · have fy := begin_clear h2
    simp [Big,along] at root fy
    omega
  have x := arm_bound right
  have y := arm_bound h2
  simp [along,across] at x y
  omega

theorem bend_occ (d : Int) (n : Nat) (p : Cell) :
    (bend d n).Occ p ↔ (Big (d,d) p ∨ (arm d n false).occ p) ∨ (arm d n true).occ p := by
  rw [bend,withEast,Mosaic.Occ,Mosaic.Occ,Mosaic.grid_occ,Path.mesh_occ,Path.mesh_occ]

theorem bend_bound {p : Cell} (hp : (bend d n).Occ p) :
    d ≤ p.1 ∧ d ≤ p.2 ∧ p.1 ≤ p.2+23 ∧ p.2 ≤ p.1+23 ∧
      p.1 ≤ width d n+7 ∧ p.2 ≤ width d n+7 := by
  rw [bend_occ] at hp
  rcases hp with (root | right) | down
  · simp [Big] at root
    unfold width
    omega
  · have b := arm_bound right
    simp [across,along] at b
    omega
  have b := arm_bound down
  simp [across,along] at b
  omega

theorem bend_free (d : Int) (n : Nat) :
    (bend d n).Free (d,d) .north ∧ (bend d n).Free (d,d) .west ∧
      ∀ i, (bend d n).Free (exitPos d n i) (mainSide i) := by
  refine ⟨?_,?_,?_⟩
  · exact .inl ⟨.inl ⟨Mosaic.grid_free _ _,.inr (by decide)⟩,.inr (by decide)⟩
  · exact .inl ⟨.inl ⟨Mosaic.grid_free _ _,.inr (by decide)⟩,.inr (by decide)⟩
  intro i
  cases i with
  | false =>
    exact .inl ⟨.inr ⟨(arm_free d n false).2,.inr (by decide)⟩,.inr (by decide)⟩
  | true => exact .inr ⟨(arm_free d n true).2,.inr (by decide)⟩

#print axioms bend_legal
#print axioms bend_bound
#print axioms bend_free

end Upper.Stair
