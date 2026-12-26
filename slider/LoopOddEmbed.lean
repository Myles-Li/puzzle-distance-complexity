-- SPDX-License-Identifier: MIT
import LoopOddSign
import LoopThreeCount

/-!
Loopover 坐标为整数对。把一个规范盘限制到非负整点，
并在盘外定义为恒等。由此可以使用全空间置换的符号及二表分类库。
-/
namespace LoopLock.Odd
open Choice PuzzleLogic SlideCore.Finishing
variable {n : Int} {P Q U V A : Board} {p q : Cell} {a b : SlideCore.Cell}

local instance insideDec (n : Int) (p : Cell) : Decidable (inside n p) := by
  unfold inside
  infer_instance

def point (p : Cell) : SlideCore.Cell := (p.1.toNat,p.2.toNat)
def raw (a : SlideCore.Cell) : Cell := ((a.1:Int),(a.2:Int))
def region (n : Int) := (cells n.toNat n.toNat).map point
def extend (n : Int) (P : Board) : SlideCore.Board := fun a =>
  if inside n (raw a) then point (P (raw a)) else a

theorem back (hp : inside n p) : raw (point p)=p := by
  simp [raw,point,Int.toNat_of_nonneg hp.1.1,Int.toNat_of_nonneg hp.2.1]

theorem turn (a : SlideCore.Cell) : point (raw a)=a := rfl

theorem point_inj (hp : inside n p) (hq : inside n q) (e : point p=point q) : p=q :=
  (back hp).symm.trans ((congrArg raw e).trans (back hq))

theorem region_mem : a∈region n ↔ inside n (raw a) := by
  rw [region,List.mem_map]
  constructor
  · rintro ⟨p,m,rfl⟩
    have h := (mem_board _ _).mp m
    rw [back h]
    exact h
  intro h
  exact ⟨raw a,(mem_board _ _).mpr h,rfl⟩

theorem live (P : Board) (h : inside n (raw a)) :
    extend n P a=point (P (raw a)) := if_pos h

theorem dead (P : Board) (h : ¬inside n (raw a)) :
    extend n P a=a := if_neg h

theorem inject (P : Board) (hp : inside n p) : extend n P (point p)=point (P p) := by
  rw [extend,back hp,if_pos hp]

theorem supported (n : Int) (P : Board) : On (region n) (extend n P) := by
  intro a h
  exact region_mem.mpr (Classical.byContradiction fun e => h (dead P e))

theorem stays (perm : BoardPerm n P) (hp : inside n (raw a)) :
    inside n (raw (extend n P a)) := by
  rw [live P hp,back (perm.valid _ hp)]
  exact perm.valid _ hp

theorem extended_inj (perm : BoardPerm n P) : Inj (extend n P) := by
  intro a b eq
  by_cases ha : inside n (raw a)
  · have hb : inside n (raw b) := by
      apply Classical.byContradiction
      intro miss
      rw [dead P miss] at eq
      exact miss (eq ▸ stays perm ha)
    rw [live P ha,live P hb] at eq
    exact congrArg point (perm.inj _ _ ha hb (point_inj (perm.valid _ ha) (perm.valid _ hb) eq))
  rw [dead P ha] at eq
  by_cases hb : inside n (raw b)
  · exact (ha (eq.symm ▸ stays perm hb)).elim
  exact eq.trans (dead _ hb)

theorem extended_perm (perm : BoardPerm n P) : Perm (extend n P) := by
  refine ⟨fun _ _ h => extended_inj perm h,?_⟩
  intro a
  by_cases ha : inside n (raw a)
  · obtain ⟨p,hp,e⟩ := perm.surj _ ha
    exact ⟨point p,(inject P hp).trans (congrArg point e)⟩
  exact ⟨a,dead P ha⟩

theorem extend_agree (h : Agrees n P Q) : extend n P=extend n Q := by
  funext a
  by_cases ha : inside n (raw a)
  · rw [live _ ha,live _ ha,h _ ha]
  rw [dead _ ha,dead _ ha]

theorem extend_id (n : Int) : extend n id=id := by
  funext a
  by_cases ha : inside n (raw a)
  · exact live _ ha
  exact dead _ ha

theorem extend_comp (P : Board) (b : BoardPerm n Q) :
    extend n (P ∘ Q)=extend n P ∘ extend n Q := by
  funext a
  by_cases ha : inside n (raw a)
  · rw [Function.comp_apply,live _ ha,live _ ha,inject P (b.valid _ ha)]
    rfl
  rw [Function.comp_apply,dead _ ha,dead _ ha,dead _ ha]

#print axioms extended_perm
#print axioms extend_comp

end LoopLock.Odd
