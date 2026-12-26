-- SPDX-License-Identifier: MIT
-- 可选点、强制弧和可选弧的完整无重复枚举。
import RibbonLayout
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RibbonLayout.Drawing
open TileCharge DirectedTRVB DirectedTRVB.Cubic
variable {W A B : Type} {m : Int} {d : Digraph W} {a : Drawing W} {z : Cell}

theorem apart_image {xs : List A} (clean : Apart xs) (f : A → B)
    (inj : ∀ x∈xs, ∀ y∈xs, f x=f y → x=y) : Apart (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    obtain ⟨never,rest⟩ := clean
    constructor
    · intro dup
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp dup
      have a := inj y (List.mem_cons_of_mem _ hy) x (by simp) eq
      exact never (a ▸ hy)
    exact ih rest (fun y hy z hz => inj y (List.mem_cons_of_mem _ hy) z (List.mem_cons_of_mem _ hz))

def ids (u : Enum W) : Enum (Option W) where
  seq := none::u.seq.map some
  every := by
    intro x; cases x with
    | none => simp
    | some w => simp [u.every]
  clean := by
    exact ⟨by simp,apart_image u.clean some (fun _ _ _ _ eq => Option.some.inj eq)⟩

def pointGroup (x : Option W) : List (Point W) := [(x,false),(x,true)]
def edgeGroup (x : Option W) : List (Link W) := [.rigid x,.free (x,false),.free (x,true)]

def points (u : Enum W) : Enum (Point W) where
  seq := gather pointGroup (ids u).seq
  every := by
    rintro ⟨x,b⟩
    exact mem_gather.mpr ⟨x,(ids u).every x,by cases b <;> simp [pointGroup]⟩
  clean := by
    apply apart_gather (ids u).clean (fun p => some p.1)
    · intro x; simp [pointGroup,Apart]
    intro x y hy
    simp [pointGroup] at hy
    rcases hy with rfl|rfl <;> rfl

def edgeSource : Link W → Option W
  | .rigid x => x
  | .free (x,_) => x

def links (u : Enum W) : Enum (Link W) where
  seq := gather edgeGroup (ids u).seq
  every := by
    intro e
    cases e with
    | rigid x => exact mem_gather.mpr ⟨x,(ids u).every x,by simp [edgeGroup]⟩
    | free e =>
      obtain ⟨x,b⟩ := e
      exact mem_gather.mpr ⟨x,(ids u).every x,by cases b <;> simp [edgeGroup]⟩
  clean := by
    apply apart_gather (ids u).clean (fun e => some (edgeSource e))
    · intro x; simp [edgeGroup,Apart]
    intro x y hy
    simp [edgeGroup] at hy
    rcases hy with rfl|rfl|rfl <;> rfl

theorem point_count (u : Enum W) : (points u).seq.length=2*(u.seq.length+1) := by
  change (gather pointGroup (ids u).seq).length=_
  rw [len_gather (n:=2) _ (fun x => by rfl)]
  simp [ids]
theorem edge_count (u : Enum W) : (links u).seq.length=3*(u.seq.length+1) := by
  change (gather edgeGroup (ids u).seq).length=_
  rw [len_gather (n:=3) _ (fun x => by rfl)]
  simp [ids]

end RibbonLayout.Drawing
#print axioms RibbonLayout.Drawing.points
#print axioms RibbonLayout.Drawing.links
#print axioms RibbonLayout.Drawing.point_count
#print axioms RibbonLayout.Drawing.edge_count
