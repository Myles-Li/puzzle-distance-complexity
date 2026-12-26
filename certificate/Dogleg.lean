-- SPDX-License-Identifier: MIT
-- 在角落直管的中部插入两格错位。起点末位可为 2 或 3，终点回到模四网格。
import TrunkBody
import HeadPack

namespace Upper.Forge
open TileCharge Pipe Units
open Grid (Kit Post Lane Scale)
open Physical (coord along across)
open Corner (flip flip_flip endBlock)

namespace Bend

def acrossRow (e : Int) : Nat → Path
  | 0 => .single (endBlock e)
  | n+1 => .move (acrossRow e n) (e+2+4*((n:Int)+1),0) .east

def control (R δ : Int) (a : Path) :=
  let a1 := a.move (12*R+3+δ,4) .south
  let a2 := a1.move (12*R+4,8) .south
  let a3 := a2.move (12*R+8,8) .east
  let a4 := a3.move (12*R+12,8) .east
  let a5 := a4.move (12*R+16,8) .east
  let a6 := a5.move (12*R+16,4) .north
  a6.move (12*R+16,0) .north

structure Row (a : Path) (e q : Int) : Prop where
  legal : a.valid
  start : a.origin (endBlock e)
  last : a.last = (q,0)
  area : ∀ p, a.occ p → e+2 ≤ p.1 ∧ p.1 ≤ q+3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3

variable {R e δ : Int} {a : Path} {p : Cell}

theorem ray (e : Int) (k : Nat) : Row (acrossRow e k) e (e+2+4*(k:Int)) := by
  induction k with
  | zero =>
    refine ⟨trivial,rfl,by simp [acrossRow,Path.last,endBlock],?_⟩
    rintro p ⟨q,h,g⟩
    change q = endBlock e at h
    subst q
    simp [endBlock,Big] at g ⊢
    omega
  | succ n ih =>
    rw [acrossRow]
    refine ⟨⟨ih.legal,?_,?_⟩,.inl ih.start,by simp [Path.last],?_⟩
    · rw [ih.last]; simp [Side.Fits]; omega
    · intro p old new
      have u := ih.area _ old
      simp [Big] at new
      omega
    · intro p h
      rcases Path.occ_move.mp h with old|new
      · have u := ih.area _ old
        omega
      simp [Big] at new
      omega

structure Hinge (a : Path) (R e : Int) : Prop where
  legal : a.valid
  start : a.origin (endBlock e)
  last : a.last = (12*R+16,0)
  area : ∀ p, a.occ p → e+2 ≤ p.1 ∧ p.1 ≤ 12*R+19 ∧ 0 ≤ p.2 ∧ p.2 ≤ 11 ∧
    (p.2 ≤ 3 ∨ 12*R+3 ≤ p.1)

theorem last_move (a : Path) (q : Cell) (d : Side) : (a.move q d).last = q := rfl

theorem turn (base : Row a e (12*R+2+δ)) (lo : 0 ≤ δ) (hi : δ ≤ 1) (space : e ≤ 12*R) :
    Hinge (control R δ a) R e := by
  refine ⟨?_,?_,rfl,?_⟩
  · simp only [control,Path.valid,last_move,Path.occ_move,base.last,Side.Fits,Big,
      base.legal,true_and,and_true]
    repeat' first | constructor | omega
    all_goals
      intro p covered
      by_cases member : a.occ p
      · have := base.area p member
        omega
      simp [member] at covered
      all_goals omega
  · simp only [control,Path.origin,base.start,true_or]
  · intro p h
    simp only [control,Path.occ_move,Big] at h
    by_cases member : a.occ p
    · have := base.area p member
      omega
    simp [member] at h
    omega

theorem Hinge.free (h : Hinge a R e) :
    a.mesh.Free (endBlock e) .west ∧ a.mesh.Free (12*R+16,0) .east := by
  constructor
  · apply Path.exposed h.legal h.start
    intro loc
    have := h.area _ loc
    simp [portNeighbor,endBlock] at this
    omega
  · apply Path.exposed h.legal (h.last ▸ a.last_origin)
    intro loc
    have := h.area _ loc
    simp [portNeighbor] at this
    omega

theorem Hinge.foot (h : Hinge a R e) (b : Big (endBlock e) p) : a.mesh.Occ p :=
  (a.mesh_occ _).mpr ⟨_,h.start,b⟩

theorem Hinge.outlet (h : Hinge a R e) (b : Big (12*R+16,0) p) : a.mesh.Occ p :=
  (a.mesh_occ _).mpr ⟨_,h.last ▸ a.last_origin,b⟩

def tune (r : Kit) (i : Bool) : Int := if i then r.plan.bias else 0
def lengths (r : Kit) : Nat := ((12*r.size.R - 1900*(r.plan.scale:Int))/4).toNat
def adjusted (r : Kit) (i : Bool) :=
  control r.size.R (tune r i) (acrossRow (r.plan.tip i) (lengths r))

variable {r : Kit} {n : Nat} {i : Bool}

theorem shift (h : Spec r n) (i : Bool) : Hinge (adjusted r i) r.size.R (r.plan.tip i) := by
  have bias : r.plan.bias ≤ 1 := h.bias
  have lo : 0 ≤ tune r i ∧ tune r i ≤ 1 := by unfold tune; split <;> omega
  have t : (r.plan.tip i:Int) = 1900*(r.plan.scale:Int)+tune r i := by
    unfold tune Physical.RootPlan.tip
    split <;> omega
  have size := h.small.2.2 i
  have wide := r.size.thick
  have sl : 0 ≤ (12*r.size.R-1900*(r.plan.scale:Int))/4 := by omega
  have eq : (r.plan.tip i:Int)+2+4*(lengths r:Int) = 12*r.size.R+2+tune r i := by
    rw [lengths,Int.toNat_of_nonneg sl]
    omega
  have source := ray (r.plan.tip i) (lengths r)
  rw [eq] at source
  exact turn source lo.1 lo.2 (by omega)

theorem on_lane (h : Spec r n) (loc : (adjusted r i).mesh.Occ (flip i p)) :
    Grid.Ink r.drawing r.plan r.size Coarse.source (Grid.ahead i Coarse.source) p := by
  have band := (shift h i).area _ ((Path.mesh_occ _ _).mp loc)
  rw [(flip_along _ _).1,(flip_along _ _).2] at band
  have deep := r.size.thick
  have wide := r.size.wide
  have eq : along i Coarse.source = 0 ∧ across i Coarse.source = 0 := by
    cases i <;> exact ⟨rfl,rfl⟩
  rcases band.2.2.2.2 with front | bend
  · apply Grid.Ink.line
    have bd := trim_props h (Grid.ahead i Coarse.source)
    simp [Lane,eq,Scale.row_zero,trim_zero (source_clear h)]
    omega
  · apply Grid.Ink.joint
    simp [Grid.Splice,Scale.Line,eq,Scale.row_zero]
    omega

theorem on_grid (h : Spec r n) (loc : (adjusted r i).mesh.Occ (flip i p)) : On n p := by
  have band := (shift h i).area _ ((Path.mesh_occ _ _).mp loc)
  have big := h.room
  have wide := r.size.wide
  have thick := r.size.thick
  rw [on_iff]
  cases i <;> simp [Corner.flip,coord] at band <;> omega

#print axioms shift
#print axioms on_grid
#print axioms on_lane

-- MARKER
end Bend
end Upper.Forge
