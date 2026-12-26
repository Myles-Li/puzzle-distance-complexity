-- SPDX-License-Identifier: MIT
-- 一条实际大格链只需逐段共面且所有大格互不重叠。无需单独交付哪些端口可用。
import Mosaic

namespace Upper.Pipe
open TileCharge Units Side

-- 面外一点。沿共面错高一格时它仍在相邻大格内。
def portNeighbor (p : Cell) : Side → Cell
  | north => (p.1+1,p.2-1)
  | east => (p.1+4,p.2+1)
  | south => (p.1+1,p.2+4)
  | west => (p.1-1,p.2+1)

theorem Side.faces {p q : Cell} {d : Side} (fit : Side.Fits p q d) :
    Big q (portNeighbor p d) ∧ Big p (portNeighbor q d.opp) := by
  cases d <;> simp [Side.Fits,Big,portNeighbor,opp] at * <;> omega

inductive Path where
  | single (p : Cell)
  | move (a : Path) (q : Cell) (d : Side)

namespace Path
def last : Path → Cell
  | .single p => p
  | .move _ q _ => q

def origin : Path → Cell → Prop
  | .single p,x => x = p
  | .move a q _,x => a.origin x ∨ x = q

def occ (a : Path) (i : Cell) := ∃ p, a.origin p ∧ Big p i

def valid : Path → Prop
  | .single _ => True
  | .move a q d => a.valid ∧ Side.Fits a.last q d ∧ ∀ i, a.occ i → ¬ Big q i

def mesh : Path → Mosaic
  | .single p => .grid p
  | .move a q d => .glue a.mesh (.grid q) a.last q d

def length : Path → Nat
  | .single _ => 1
  | .move a _ _ => a.length+1

theorem last_origin (a : Path) : a.origin a.last := by
  cases a with
  | single _ => rfl
  | move _ _ _ => exact .inr rfl

theorem mesh_count (a : Path) : a.mesh.count = 4*a.length := by
  induction a with
  | single => rfl
  | move a q d ih =>
    rw [mesh,Mosaic.count,ih,length]
    change 4*a.length+4 = _
    omega

theorem occ_move {a : Path} {q i : Cell} {d : Side} :
    (a.move q d).occ i ↔ a.occ i ∨ Big q i := by
  constructor
  · rintro ⟨p,h,e⟩
    rcases h with h | h
    · exact .inl ⟨p,h,e⟩
    · subst p
      exact .inr e
  · rintro (⟨p,h,e⟩ | e)
    · exact ⟨p,.inl h,e⟩
    · exact ⟨q,.inr rfl,e⟩

theorem mesh_occ (a : Path) (i : Cell) : a.mesh.Occ i ↔ a.occ i := by
  induction a with
  | single p =>
    rw [mesh,Mosaic.grid_occ]
    simp [occ,origin]
  | move a q d ih => rw [mesh,Mosaic.Occ,ih,Mosaic.grid_occ,occ_move]

theorem exposed {a : Path} (h : a.valid) {p : Cell} {d : Side} (inPath : a.origin p)
    (free : ¬ a.occ (portNeighbor p d)) : a.mesh.Free p d := by
  induction a with
  | single q =>
    change p = q at inPath
    subst q
    exact Mosaic.grid_free _ _
  | move a q e ih =>
    obtain ⟨va,fit,_⟩ := h
    have far := fun x => free (occ_move.mpr (.inl x))
    have out := fun x => free (occ_move.mpr (.inr x))
    rw [mesh,Mosaic.Free]
    rcases inPath with ha | same
    · refine .inl ⟨ih va ha far,?_⟩
      by_cases x : p = a.last
      · right
        intro y
        subst p d
        exact out (faces fit).1
      · exact .inl x
    · subst p
      refine .inr ⟨Mosaic.grid_free _ _,.inr ?_⟩
      intro y
      subst d
      exact far ⟨a.last,a.last_origin,(faces fit).2⟩

theorem legal {a : Path} (h : a.valid) : a.mesh.Legal := by
  induction a with
  | single => trivial
  | move a q d ih =>
    obtain ⟨va,fit,dis⟩ := h
    have free := exposed va a.last_origin (fun g => dis _ g (faces fit).1)
    exact ⟨ih va,trivial,free,Mosaic.grid_free _ _,fit,fun i hi z =>
      dis i ((a.mesh_occ _).mp hi) ((Mosaic.grid_occ _ _).mp z)⟩

-- 每个暴露端面一扇确定的门。按任意一门起走，管网和初盘固定。
theorem tubing {a : Path} (h : a.valid) :
    ∃ s : Net, Packed s ∧ total Unit.boxes s = 4*a.length ∧ total Unit.dots s = 0 ∧
      (∀ i, Has s i ↔ a.occ i) ∧
      (∀ p d, a.origin p → ¬ a.occ (portNeighbor p d) →
        Unit.box (wall p d).m ∈ s ∧ ∀ P, Closed s P → Open P (cap p d) → All P s) := by
  obtain ⟨s,g,b,d,cov,doors⟩ := Mosaic.port_net (legal h)
  exact ⟨s,g,b.trans a.mesh_count,d,fun i => (cov i).trans (a.mesh_occ i),
    fun p e hp far => doors p e (exposed h hp far)⟩

-- 根管整个处于第一象限，西北大格以原点为左上角。
theorem root_tube {a : Path} (h : a.valid) (corner : a.origin (0,0))
    (board : ∀ p, a.origin p → 0 ≤ p.1) :
    ∃ s : Net, Packed s ∧ total Unit.boxes s = 4*a.length ∧ total Unit.dots s = 0 ∧
      (∀ i, Has s i ↔ a.occ i) ∧ Unit.box (tile (0,0) false false) ∈ s ∧ Reach s (0,0) := by
  have out : ¬ a.occ (portNeighbor (0,0) west) := by
    rintro ⟨p,hp,b⟩
    have ne := board _ hp
    simp [portNeighbor,Big] at b
    omega
  obtain ⟨s,g,b,d,cov,root⟩ := Mosaic.root_net (legal h) (exposed h corner out)
  exact ⟨s,g,b.trans a.mesh_count,d,fun i => (cov i).trans (a.mesh_occ i),root⟩

#print axioms legal
#print axioms tubing
#print axioms root_tube
end Path
end Upper.Pipe
