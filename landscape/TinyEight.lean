/-
SPDX-License-Identifier: MIT
满盘上由左上角连续向右、向下的等长路径，均由一个二进制字编码。
三循环盘最近的严格降分盘恰有 8 个，这对每个 n≥5 都成立。
-/
import TinyDrop
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth

theorem monotone_words (x : Normal n) (k j : Nat) :
    level (word k j x).2=level x.2+(k:Int) := by
  induction k generalizing x j with
  | zero => simp [word]
  | succ k ih =>
    rw [word,ih]
    change level (nextAt x.2 j)+(k:Int)=_
    rw [one]
    omega

theorem level_upper (w : Walk (RealEdge n) x k y) :
    level y.2≤level x.2+(k:Int) := by
  induction w with
  | root => simp
  | @snoc k u y _ e ih =>
    have h := e.2.2.1
    unfold Adj at h
    unfold level at ih ⊢
    omega

theorem decode_words (p : Walk (RealEdge n) x k y)
    (eq : level y.2=level x.2+(k:Int)) : ∃ j, j<2^k ∧ word k j x=y := by
  induction k generalizing x with
  | zero => cases p; exact ⟨0,by decide,rfl⟩
  | succ k ih =>
    have back := reverse_path p
    cases back with
    | @snoc _ u z tail h =>
      have e := edge_rev h
      have w := reverse_path tail
      have low := level_upper w
      have near := e.2.2.1
      have more : level u.2=level x.2+1 := by
        unfold Adj at near
        unfold level at low eq ⊢
        omega
      obtain ⟨j,b,decode⟩ := ih w (by omega)
      have step : u=Belt.next x u.2 := Prod.ext e.2.2.2.1 rfl
      rw [Nat.pow_succ]
      rcases near with ⟨row,_⟩|⟨col,_⟩
      · have right : u.2=Mark.east x.2 := by
          unfold level at more
          exact Prod.ext row.symm (by simp [Mark.east];omega)
        refine ⟨2*j,by omega,?_⟩
        rw [word,show 2*j/2=j by omega]
        have a : Breadth.step x (2*j)=u := by
          unfold Breadth.step nextAt
          rw [if_pos (by omega),←right]
          exact step.symm
        rw [a,decode]
      have down : u.2=Mark.south x.2 := by
        unfold level at more
        exact Prod.ext (by simp [Mark.south];omega) col.symm
      refine ⟨2*j+1,by omega,?_⟩
      rw [word,show (2*j+1)/2=j by omega]
      have a : Breadth.step x (2*j+1)=u := by
        unfold Breadth.step nextAt
        rw [if_neg (by omega),←down]
        exact step.symm
      rw [a,decode]

def board8 (n : Nat) (i : Fin 8) : Normal n := flip (word 3 i.val (flip (rowGoal n)))

theorem eight (big : 5≤n) :
    (∀ i j, board8 n i=board8 n j → i=j) ∧
    (∀ y : Normal n, nearest y ↔ ∃ i, board8 n i=y) := by
  have origin := flip_full (goal_full (show 0<n by omega))
  have start : (flip (rowGoal n)).2=(1,1) := at_corner rfl
  have fit : room n 3 (flip (rowGoal n)).2 := by rw [start];simp [room];omega
  constructor
  · intro i j eq
    have e := congrArg flip eq
    simp only [board8,twice_flip] at e
    exact Fin.ext (word_inj origin fit i.isLt j.isLt e)
  intro y
  rw [nearest_iff big]
  constructor
  · rintro ⟨w,lev⟩
    have spot := (walk_full origin w).1.blank
    have h : level (flip y).2=level (flip (rowGoal n)).2+(3:Nat) := by
      rw [start]; simp only [InBoard,level,potential] at spot lev ⊢;omega
    obtain ⟨j,b,e⟩ := decode_words w h
    refine ⟨⟨j,b⟩,?_⟩
    change flip (word 3 j (flip (rowGoal n)))=y
    rw [e,twice_flip]
  rintro ⟨i,rfl⟩
  have w := written origin fit i.val
  unfold shell board8
  rw [twice_flip]
  have count := monotone_words (flip (rowGoal n)) 3 i.val
  rw [start] at count
  have spot := (walk_full origin w).1.blank
  refine ⟨w,?_⟩
  simp only [level,potential,InBoard] at count spot ⊢
  omega

#print axioms eight
end Geo.Basin.Tiny
