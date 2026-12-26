-- SPDX-License-Identifier: MIT
import LoopOddCapacity

/-!
把全空间视角的补全限制到真实棋盘。原盘之外始终为恒等，
因此每张实际表恰好对应一个全空间代表。
-/
namespace LoopLock.Odd
open Choice PuzzleLogic SlideCore.Finishing
variable {n : Int} {P Q U V T : Board} {A : SlideCore.Board} {p q : Cell}

def restrict (A : SlideCore.Board) : Board := fun p => raw (A (point p))

theorem fill_off (f : Filled (extend n U) (extend n V) A)
    {a : SlideCore.Cell} (out : ¬inside n (raw a)) : A a=a :=
  (f.2 a).elim (fun e => e.trans (dead U out)) (fun e => e.trans (dead V out))

theorem restrict_choice (u : BoardPerm n U) (v : BoardPerm n V)
    (f : Filled (extend n U) (extend n V) A) (hp : inside n p) :
    restrict A p=U p ∨ restrict A p=V p := by
  rcases f.2 (point p) with e|e
  · left
    rw [restrict,e,inject _ hp,back (u.valid _ hp)]
  right
  rw [restrict,e,inject _ hp,back (v.valid _ hp)]

theorem normalized (f : Filled (extend n U) (extend n V) A) :
    extend n (restrict A)=A := by
  funext a
  by_cases valid : inside n (raw a)
  · exact live (restrict A) valid
  exact (dead _ valid).trans (fill_off f valid).symm

theorem restrict_ok (u : BoardPerm n U) (v : BoardPerm n V)
    (f : Filled (extend n U) (extend n V) A) : Both n U V (restrict A) := by
  refine ⟨⟨?_,?_,?_⟩,fun _ hp => restrict_choice u v f hp⟩
  · intro p hp
    rcases restrict_choice u v f hp with e|e
    · rw [e]; exact u.valid _ hp
    rw [e]; exact v.valid _ hp
  · intro p q hp hq e
    have eq : A (point p)=A (point q) := congrArg point e
    exact point_inj hp hq (f.1.1 _ _ eq)
  intro p hp
  obtain ⟨a,e⟩ := f.1.2 (point p)
  have valid : inside n (raw a) := by
    apply Classical.byContradiction
    intro bad
    rw [fill_off f bad] at e
    rw [e,back hp] at bad
    exact bad hp
  exact ⟨raw a,valid,(congrArg raw e).trans (back hp)⟩

theorem ext_ok (f : Both n U V T) : Filled (extend n U) (extend n V) (extend n T) := by
  refine ⟨extended_perm f.1,?_⟩
  intro a
  by_cases valid : inside n (raw a)
  · rw [live _ valid,live _ valid,live _ valid]
    exact (f.2 _ valid).imp (congrArg point) (congrArg point)
  exact .inl ((dead T valid).trans (dead U valid).symm)

theorem agree_iff (u : BoardPerm n U) (v : BoardPerm n V) :
    extend n U=extend n V ↔ Agrees n U V := by
  refine ⟨?_,extend_agree⟩
  intro e p hp
  have a := congrFun e (point p)
  rw [inject _ hp,inject _ hp] at a
  exact point_inj (u.valid _ hp) (v.valid _ hp) a

def Possible (n : Int) (T : Board) :=
  ∃ P w, BoardPerm n P ∧ Table n P T ∧ Reaches n P w

theorem regular (pos : 0<n) (odd : n%2=1) (h : Possible n T) :
    Regular (region n) (extend n T) := by
  obtain ⟨P,w,_,u,r⟩ := h
  exact ⟨supported n T,even_table pos odd r u⟩

theorem all_even (pos : 0<n) (odd : n%2=1) (u : BoardPerm n U) (v : BoardPerm n V)
    (free : ∀ A, Both n U V A → Possible n A) :
    AllEven (region n) (extend n U) (extend n V) := by
  intro A f
  have g := regular pos odd (free _ (restrict_ok u v f))
  rw [normalized f] at g
  exact g

#print axioms normalized
#print axioms restrict_ok
#print axioms ext_ok
#print axioms agree_iff
#print axioms all_even

end LoopLock.Odd
