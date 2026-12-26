/- SPDX-License-Identifier: MIT
   将投影预算与三行带前缀的判据接入 Strict 所需的缩放键值。-/
import ProjectionSearch
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1200000

theorem scaled_key {n b p g Z scale score MS C Q M L : Nat}
    (size : 1≤b ∧ 65536*b≤n ∧ 4096*p≤n)
    (over : Z≤4*p*n) (path : g+M≤MS+2*Z) (off : L≤Z)
    (lb : 16*MS+n*n ≤ 16*C)
    (localBound : Q ≤ M + 2*L + 580*n*b + 4*b)
    (pos : 0<scale) (allowed : 32*score ≤ scale*(32*Q+n*n)) :
    scale*g+score < scale*C := by
  have eb := Nat.mul_le_mul_left n size.2.1
  have ep := Nat.mul_le_mul_right n size.2.2
  have low := Nat.mul_le_mul_right b (show 1≤n by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm n 65536,Nat.mul_assoc] at eb
  rw [Nat.mul_assoc] at ep over
  rw [Nat.mul_assoc] at localBound
  rw [Nat.one_mul] at low
  have unscaled : 32*g+(32*Q+n*n)<32*C := by omega
  have paid := Nat.mul_lt_mul_of_pos_left unscaled pos
  rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm scale 32,Nat.mul_assoc,
      ←Nat.mul_assoc scale 32 C,Nat.mul_comm scale 32,Nat.mul_assoc 32 scale C] at paid
  omega

variable {T : Type} [DecidableEq T]
theorem strict_key (n b : Nat) (k : Int) (x y : Box T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (all : List T) (distinct : Distinct all) (full : ∀ i, i∈all)
    (size : all.length+1=n*n)
    (room : 1≤b ∧ 65536*(b:Int)≤n ∧ 2*k=n)
    (long : ∀ i, (n:Int) ≤ 32*(budgetH x y i:Int))
    (J : Bool → Box T → Nat) (factor : Nat)
    (JV : J true x ≤ factor*total (all.map (mdV x y)))
    (JH : J false x ≤ factor*total (all.map (mdH x y)))
    {p g Z scale score MS C : Nat}
    (bands : 4096*p≤n) (over : Z≤4*p*n)
    (path : g+(total (all.map (mdV x y))+total (all.map (mdH x y)))≤MS+2*Z)
    (off : total (all.map (detour k x y))≤Z)
    (lb : 16*MS+n*n ≤ 16*C) (pos : 0<scale)
    (allowed : 32*score ≤ scale*(32*joint (Y:=View) project (rule n) b J factor x y+n*n)) :
    scale*g+score<scale*C := by
  have bound := joint_bound n b k x y left right all distinct full size room long J factor JV JH
  refine scaled_key ⟨room.1,by omega,bands⟩ over path off lb ?_ pos allowed
  rw [Int.mul_assoc] at bound
  rw [Nat.mul_assoc]
  omega

#print axioms strict_key
end Parking
