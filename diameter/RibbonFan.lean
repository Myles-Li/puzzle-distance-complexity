-- SPDX-License-Identifier: MIT
-- 一个穿越框的可选弧证明。五段的端点按图面从右向左排列。
import RibbonInsert
namespace Weave
open ArcNet Wire Site Marked Fork Fork.Row
variable {X C A : Type}

def lane : Row → Lane
  | r0 => 3
  | r1 => 2
  | r2 => 1
  | r3 => 0

def lift (e : Arc (Site A)) := mapArc slot e
def arm (r : Row) (b : Bool) : Arc (Site (Site A)) := (Ribbon.upstream r,b)

theorem lift_inj : Injective (@lift A) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  exact Prod.ext (slot_inj (congrArg Prod.fst h)) (congrArg (fun z : Arc (Site (Site A)) => z.2) h)

theorem lift_eq (e u : Arc (Site A)) : lift e = lift u ↔ e = u :=
  ⟨fun h => lift_inj h,congrArg _⟩

theorem apart_arm (e : Arc (Site A)) (r : Row) (b : Bool) : lift e ≠ arm r b := by
  intro h
  apply tag_branch e r b
  have eq := congrArg Prod.snd h
  exact Prod.ext (flip_inj (congrArg Prod.fst h)) eq

theorem arm_apart (r : Row) (b : Bool) (e : Arc (Site A)) : arm r b ≠ lift e :=
  Ne.symm (apart_arm _ _ _)

theorem arm_eq (r t : Row) (b c : Bool) :
    (arm r b : Arc (Site (Site A))) = arm t c ↔ r=t ∧ b=c := by
  cases r <;> cases t <;> simp [arm,Ribbon.upstream,site,flipRow]

def fan (i : Nat) (x : Item (Site A) C) : List (Item (Site (Site A)) C) :=
  [⟨⟨lift x.p.a,arm r0 true,apart_arm _ _ _⟩,(x.key.1,.wing i 3)⟩,
   ⟨⟨arm r0 false,arm r1 true,fun eq => Bool.noConfusion (congrArg Prod.snd eq)⟩,
      (.wing i 3,.wing i 2)⟩,
   ⟨⟨arm r1 false,arm r2 true,fun eq => Bool.noConfusion (congrArg Prod.snd eq)⟩,
      (.wing i 2,.wing i 1)⟩,
   ⟨⟨arm r2 false,arm r3 true,fun eq => Bool.noConfusion (congrArg Prod.snd eq)⟩,
      (.wing i 1,.wing i 0)⟩,
   ⟨⟨arm r3 false,lift x.p.b,arm_apart _ _ _⟩,(.wing i 0,x.key.2)⟩]

def spread (i : Nat) (l : List (Item (Site A) C)) (x : Item (Site A) C)
    (r : List (Item (Site A) C)) :=
  goods lift lift_inj l ++ (fan i x ++ goods lift lift_inj r)

theorem fan_edges (i : Nat) (x : Item (Site A) C) :
    pairs (fan i x) = vertical x.p [] := rfl

theorem goods_edges (xs : List (Item (Site A) C)) :
    pairs (goods lift lift_inj xs) = Ribbon.Box.sendOn (pairs xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x.moves lift lift_inj).p :: pairs (goods lift lift_inj xs) =
      (x.moves lift lift_inj).p :: Ribbon.Box.sendOn (pairs xs)
    rw [ih]

theorem spread_edges (i : Nat) (l r : List (Item (Site A) C)) (x : Item (Site A) C) :
    ∀ v, v ∈ vertical x.p (pairs l ++ pairs r) ↔ v ∈ pairs (spread i l x r) := by
  intro v
  rw [spread,pairs_join,pairs_join,fan_edges,goods_edges,goods_edges,
      Ribbon.Box.front,Ribbon.Box.carry_join,Ribbon.Box.front]
  simp only [Ribbon.Box.sendOn,List.map_nil,List.append_nil,DirectedTRVB.mem_plus]
  exact or_left_comm

variable [DecidableEq A]

theorem lift_queue (i : Nat) (e : Arc (Site A)) (x : Item (Site A) C) :
    queue (lift e) (fan i x) = inlets e x := by
  by_cases ha : e = x.p.a
  · subst e
    simp [fan,queue,inlets,lift_eq,apart_arm,x.p.ne]
  simp [fan,queue,inlets,lift_eq,apart_arm,ha]

theorem arm_queue (i : Nat) (r : Row) (b : Bool) (x : Item (Site A) C) :
    queue (arm r b) (fan i x) = [(.wing i (lane r),!b)] := by
  cases r <;> cases b <;> simp [fan,queue,inlets,arm_eq,arm_apart,lane]
end Weave

