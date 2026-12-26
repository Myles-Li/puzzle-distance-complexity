/- SPDX-License-Identifier: MIT
   单块的受保护路线嵌入任意多跟踪块的棋盘。-/
import PathTools
import PatternSearch
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

variable [DecidableEq T] {i : T}

def put (s : Board T) (i : T) (x : Pos) : Board T :=
  fun j => if j=i then x else s j

def billOne (i : T) (amount : Nat) : Cost T :=
  fun j => if j=i then amount else 0

@[simp] theorem put_self (s : Board T) (i : T) (x : Pos) : put s i x i=x := by simp [put]
@[simp] theorem put_other (s : Board T) (x : Pos) {j : T} (ne : j≠i) : put s i x j=s j :=
  by simp [put,ne]

theorem travel_lift {free : Pos → Prop} {tile target : Pos} {paid : Nat}
    (run : PatternSearch.Travel PatternSearch.Neighbor free tile z target w a paid)
    (init : s i=tile) (ok : Proper n s z)
    (space : ∀ x, free x → InBoard n x ∧ ∀ j, j≠i → s j≠x) :
    ∃ V H : Nat, V+H=paid ∧
      Path n s z (put s i target) w (billOne i V) (billOne i H) a := by
  induction run generalizing s with
  | stop =>
    have eq : put s i (s i) = s := by funext j; by_cases eq : j=i <;> simp [put,eq]
    have ze : billOne i 0 = zero := by funext j; simp [billOne,zero]
    rw [←init,eq]
    exact ⟨0,0,rfl,by rw [ze]; exact .stay _ _⟩
  | @pass tile z x target stopAt steps paid edge openX avoid _ ih =>
    obtain ⟨bound,others⟩ := space x openX
    have clear : ∀ j, s j≠x := by
      intro j
      by_cases eq : j=i
      · subst j; rw [init]; exact Ne.symm avoid
      · exact others _ eq
    have step := liftClear (free_step bound (show Adj z x from edge) clear)
    obtain ⟨V,H,pay,rest⟩ := ih init (preserve step ok) space
    rw [Nat.add_comm steps 1]
    exact ⟨V,H,pay,before step rest⟩
  | @slide tile z target stopAt steps paid edge _ ih =>
    have touch : ∀ j, s j=tile ↔ j=i := by
      intro j
      exact ⟨fun e => ok.unique j i (e.trans init.symm),fun e => by rw [e,init]⟩
    have step := Path.step (s:=s) (z:=z) (w:=tile) (n:=n)
      (by rw [←init]; exact ok.labeled i) edge
    have shift : scatter s z tile = put s i z := by
      funext j; simp [scatter,touch,put]
    rw [shift] at step
    have space' : ∀ x, free x → InBoard n x ∧ ∀ j, j≠i → put s i z j≠x := by
      intro x hx
      exact ⟨(space x hx).1,fun j ne => by rw [put_other _ _ ne]; exact (space x hx).2 _ ne⟩
    obtain ⟨V,H,pay,rest⟩ := ih (put_self _ _ _) (preserve step ok) space'
    have all := step.join rest
    have pp : put (put s i z) i target = put s i target := by
      funext j; by_cases h : j=i <;> simp [put,h]
    rw [pp,Nat.add_comm 1] at all
    have charge (axis : Bool) (m : Nat) :
        plus (price axis s z tile) (billOne i m)=
          billOne i ((if vertical z tile=axis then 1 else 0)+m) := by
      funext j
      by_cases e : j=i <;> by_cases ax : vertical z tile=axis <;>
        simp [plus,price,ax,toll,zero,billOne,touch,e,init]
    rw [charge,charge] at all
    refine ⟨_,_,?_,all⟩
    cases vertical z tile <;> simp <;> omega

theorem single_lift {free : Pos → Prop} {tile target : Pos} {paid : Nat}
    (run : PatternSearch.Travel PatternSearch.Neighbor free tile z target w a paid)
    (init : s i=tile) (ok : Proper n s z)
    (space : ∀ x, free x → InBoard n x ∧ ∀ j, j≠i → s j≠x)
    (opt : paid = (tile.1-target.1).natAbs + (tile.2-target.2).natAbs) :
    Path n s z (put s i target) w (billOne i (tile.1-target.1).natAbs)
      (billOne i (tile.2-target.2).natAbs) a := by
  obtain ⟨V,H,eq,path⟩ := travel_lift run init ok space
  have low := lower path i
  simp [put,billOne,init] at low
  rw [show (tile.1-target.1).natAbs=V by omega,show (tile.2-target.2).natAbs=H by omega]
  exact path

#print axioms single_lift
end Parking
