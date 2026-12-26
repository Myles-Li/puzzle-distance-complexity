/- SPDX-License-Identifier: MIT
   预先约定向上或向下走，直达一条不含标号的行。-/
import AssignPark
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

def up (n : Int) (b : Nat) (z : Pos) := decide (n < z.1+b)
def launchPay (n : Int) (b : Nat) (z x : Pos) : Nat :=
  if x.2=z.2 ∧ (if up n b z then z.1-b≤x.1 ∧ x.1<z.1 else z.1<x.1 ∧ x.1≤z.1+b)
  then 1 else 0

theorem release_down (ok : Proper n s z)
    (xs : List T) (cover : ∀ i, i∈xs) (bound : xs.length≤b)
    (room : z.1+b≤n) :
    ∃ (t : Board T) (w : Pos) (v : Cost T) (d : Nat), d ≤ b ∧ Path n s z t w v zero d ∧
      (∀ i, (t i).1≠w.1) ∧ (∀ i, (t i).2=(s i).2) ∧
      (∀ i, v i ≤ 1 ∧ (0 < v i → (s i).2=z.2 ∧ z.1<(s i).1 ∧ (s i).1≤z.1+b)) := by
  obtain ⟨r,left,right,empty⟩ := hole b (xs.map (fun i => (s i).1)) z.1 (z.1+b)
    (by rw [List.length_map]; omega)
  have no (i : T) : (s i).1 ≠ r :=
    fun e => empty (List.mem_map.mpr ⟨i,cover i,e⟩)
  have sz := ok.blank; unfold InBoard at sz
  have eq := Int.toNat_of_nonneg (a:=r-z.1) (by omega)
  have path := down (n:=n) (s:=s) z.1 z.2 (r-z.1).toNat (by omega)
  rw [show z.1+((r-z.1).toNat:Int)=r by omega] at path
  refine ⟨_,_,_,_,by omega,liftClear path,?_,?_,?_⟩
  · intro i
    have ne := no i
    unfold shift; split <;> dsimp <;> omega
  · exact fun i => shifted_column i
  · intro i; unfold bill; split <;> omega

theorem release (ok : Proper n s z)
    (xs : List T) (cover : ∀ i, i∈xs) (bound : xs.length≤b) (room : 2*(b:Int)≤n) :
    ∃ (t : Board T) (w : Pos) (v : Cost T) (d : Nat), d ≤ b ∧ Path n s z t w v zero d ∧
      (∀ i, (t i).1≠w.1) ∧ (∀ i, (t i).2=(s i).2) ∧
      (∀ i, v i ≤ launchPay n b z (s i)) := by
  let f := up n b z
  have dim : (turn n f false z).1+b≤n := by
    simp [turn,flipA,f,up]; split <;> omega
  obtain ⟨t,w,v,d,l,path,row,col,fees⟩ :=
    release_down (proper_turn ok f false) xs cover bound dim
  have back := path.flip f false
  rw [board_twice,turn_twice] at back
  refine ⟨_,_,_,_,l,back,?_,?_,?_⟩
  · intro i; simpa [turn,turned] using row i
  · intro i; simpa [turn,turned,flipA] using col i
  · intro i
    have fee := fees i
    simp only [turned,turn] at fee
    unfold launchPay
    change v i ≤ if (s i).2=z.2 ∧
        (if f then z.1-b≤(s i).1 ∧ (s i).1<z.1 else z.1<(s i).1 ∧ (s i).1≤z.1+b)
        then 1 else 0
    cases ef : f <;> simp [flipA,ef] at fee ⊢ <;> split <;> omega

#print axioms release
end Parking
