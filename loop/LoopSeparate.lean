-- 不交并的最少路径覆盖数可加。从任意混排中删去另一分量只能减少断点总数。
import LoopUnion
namespace LoopLock.SumGraph
open LoopLock

def sift (c : Bool) : List Int → List Int
  | [] => []
  | i::xs => if color i=c then raw i :: sift c xs else sift c xs

theorem sift_tag (c d : Bool) (i : Int) (xs : List Int) :
    sift c (tag d i :: xs) = if d=c then i :: sift c xs else sift c xs := by
  rw [sift,tag_color,tag_raw]

theorem sift_mem {c : Bool} {x : Int} {xs : List Int} :
    x ∈ sift c xs ↔ tag c x ∈ xs := by
  induction xs with
  | nil => simp [sift]
  | cons i xs ih =>
    rw [←color_tag i,sift_tag]
    by_cases e : color i=c
    · rw [if_pos e,e,List.mem_cons,List.mem_cons,ih,tag_eq]
      simp
    · rw [if_neg e,List.mem_cons,ih,tag_eq]
      simp [Ne.symm e]

theorem sift_distinct {xs : List Int} (d : distinct xs) (c : Bool) : distinct (sift c xs) := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    rw [sift]
    split
    · next e =>
      refine ⟨?_,ih d.2⟩
      intro h
      have t := sift_mem.mp h
      rw [←e,color_tag] at t
      exact d.1 t
    · exact ih d.2

theorem sift_order {vs ws pi : List Int} (o : Order (unionV vs ws) pi) :
    Order vs (sift false pi) ∧ Order ws (sift true pi) := by
  refine ⟨⟨sift_distinct o.diff _,?_⟩,⟨sift_distinct o.diff _,?_⟩⟩
  · intro i; rw [sift_mem,o.members,member_left]
  · intro i; rw [sift_mem,o.members,member_right]

def rise (es : List Slot) (u : Int) : List Int → Nat
  | [] => 1
  | v::_ => gap es u v

theorem pieces_cons (es : List Slot) (u : Int) (xs : List Int) :
    pieces es (u::xs) = rise es u xs + pieces es xs := by
  cases xs with
  | nil => rfl
  | cons v xs => simp only [pieces,breaksFrom,rise]; omega

theorem rise_le (es : List Slot) (u : Int) (xs : List Int) : rise es u xs ≤ 1 := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons v xs => exact gap_le _ _ _

theorem other_cross (es fs : List Slot) (x y : Int) :
    ¬adjacent (unionE es fs) (tag true x) (tag false y) :=
  fun h => cross_adj es fs y x (Or.symm h)

theorem rise_left (es fs : List Slot) (u : Int) (xs : List Int) :
    rise es u (sift false xs) ≤ rise (unionE es fs) (tag false u) xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons v xs =>
    rw [←color_tag v,sift_tag]
    cases color v with
    | false => simp [rise,gap,left_adj]
    | true => simpa [rise,gap,cross_adj] using rise_le es u (sift false xs)

theorem rise_right (es fs : List Slot) (u : Int) (xs : List Int) :
    rise fs u (sift true xs) ≤ rise (unionE es fs) (tag true u) xs := by
  cases xs with
  | nil => exact Nat.le_refl _
  | cons v xs =>
    rw [←color_tag v,sift_tag]
    cases color v with
    | true => simp [rise,gap,right_adj]
    | false => simpa [rise,gap,other_cross] using rise_le fs u (sift true xs)

theorem sift_bound (es fs : List Slot) (pi : List Int) :
    pieces es (sift false pi)+pieces fs (sift true pi) ≤ pieces (unionE es fs) pi := by
  induction pi with
  | nil => exact Nat.le_refl _
  | cons u pi ih =>
    rw [←color_tag u,sift_tag,sift_tag]
    cases color u with
    | false =>
      have a := rise_left es fs (raw u) pi
      simp only [Bool.false_eq_true,if_false,if_true,pieces_cons]; omega
    | true =>
      have a := rise_right es fs (raw u) pi
      simp only [Bool.true_eq_false,if_false,if_true,pieces_cons]; omega

#print axioms sift_bound
end LoopLock.SumGraph

namespace LoopLock.SumGraph

theorem right_pieces (es fs : List Slot) (ys : List Int) :
    pieces (unionE es fs) (ys.map (tag true))=pieces fs ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.map_cons,pieces_cons,pieces_cons,ih]
    cases ys <;> simp [rise,gap,right_adj]

theorem union_pieces (es fs : List Slot) (xs ys : List Int) :
    pieces (unionE es fs) (unionV xs ys)=pieces es xs+pieces fs ys := by
  induction xs with
  | nil => simpa [unionV,pieces] using right_pieces es fs ys
  | cons x xs ih =>
    have e : unionV (x::xs) ys=tag false x::unionV xs ys := rfl
    rw [e,pieces_cons,pieces_cons,ih]
    have t : rise (unionE es fs) (tag false x) (unionV xs ys)=rise es x xs := by
      cases xs with
      | nil => cases ys <;> simp [unionV,rise,gap,cross_adj]
      | cons i xs => simp [unionV,rise,gap,left_adj]
    rw [t,Nat.add_assoc]

theorem sum_pc {vs ws : List Int} (a : distinct vs) (b : distinct ws)
    (es fs : List Slot) :
    pc (unionV vs ws) (unionE es fs)=pc vs es+pc ws fs := by
  have d := union_distinct a b
  obtain ⟨xs,hx,x⟩ := pc_order a es
  obtain ⟨ys,hy,y⟩ := pc_order b fs
  have le := pc_le d (unionE es fs) (union_order hx hy)
  rw [union_pieces,x,y] at le
  obtain ⟨pi,ord,z⟩ := pc_order d (unionE es fs)
  have orders := sift_order ord
  have t := sift_bound es fs pi
  have u := pc_le a es orders.1
  have v := pc_le b fs orders.2
  omega

#print axioms sum_pc
end LoopLock.SumGraph
