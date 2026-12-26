-- SPDX-License-Identifier: MIT
import TinyWords

/-!
一个方向的核验。若会越界，记零。否则必须给出被挪动的牌号。
仅当其曼哈顿贡献下降时，才须给出新盘在原表内的地址并取其后缀计数。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1200000

def dest (p : Nat) : Dir → Option Nat
  | .up => if p<5 then none else some (p-5)
  | .dn => if p<20 then some (p+5) else none
  | .lt => if p%5=0 then none else some (p-1)
  | .rt => if p%5=4 then none else some (p+1)

variable {c v i p k a : Nat} {d : Dir} {x : Normal 5}

theorem dest_off (small : p<25) (h : dest p d=none) :
    ¬InBoard 5 (advance (xy p) d) := by
  cases d <;> simp [dest] at h <;> simp only [InBoard,advance,xy] <;> omega

theorem dest_on (small : p<25) (h : dest p d=some v) :
    xy v=advance (xy p) d := by
  cases d <;> simp only [dest] at h <;> split at h <;> cases h <;>
    apply Prod.ext <;> simp only [advance,xy] <;> omega

theorem transfer_iff (e : RealEdge 5 (board c) x)
    (target : x.2=xy v) (cap : i<24) (digitEq : digit (c/32) i=v) :
    score 5 (board c)=score 5 x+1 ↔ taxi i v=taxi i (c%32)+1 := by
  let j : Number 5 := ⟨i,cap⟩
  have hit : (board c).1 j=x.2 := (congrArg xy digitEq).trans target.symm
  have land : x.1 j=(board c).2 := by rw [e.2.2.2.1]; simp [scatter,hit]
  have same (a : Number 5) (diff : a≠j) :
      weight (rowGoal 5) (board c) a=weight (rowGoal 5) x a := by
    have away : (board c).1 a≠x.2 := fun h => diff (e.1.unique _ _ (h.trans hit.symm))
    unfold weight
    rw [e.2.2.2.1]
    simp [scatter,away]
  have balance := Belt.transfer (weight (rowGoal 5) (board c)) (weight (rowGoal 5) x)
    (labels 5) (clean_labels 5) j (complete_labels 5 j) same
  have old : weight (rowGoal 5) (board c) j=taxi i v := by
    rw [weight,hit,target,taxi_eq]; rfl
  have new : weight (rowGoal 5) x j=taxi i (c%32) := by
    rw [weight,land,taxi_eq]; rfl
  unfold score manhattan
  omega

def indexed (root extra : Table) : Domain :=
  fun y k => ∃ j, board (root.lookup j).1=y ∧ (extra.lookup j).1=k

def inspect (root extra : Table) (c : Nat) (d : Dir) (a : Nat) : Option Nat :=
  match dest (c%32) d with
  | none => some 0
  | some v =>
    let i := a%24
    if digit (c/32) i=v then
      if taxi i v=taxi i (c%32)+1 then
        let t := (root.lookup (a/24)).1
        if t%32=v ∧ check c t i=true then some (extra.lookup (a/24)).1 else none
      else some 0
    else none

theorem inspect_ok (root extra : Table) (full : Belt.Solid 5 (board c))
    (eq : inspect root extra c d a=some k) :
    Child (indexed root extra) (board c) d k := by
  have b := full.1.blank
  change InBoard 5 (xy (c%32)) at b
  simp only [InBoard,xy] at b
  have small : c%32<25 := by omega
  unfold inspect at eq
  cases hit : dest (c%32) d with
  | none =>
    rw [hit] at eq
    exact Or.inl ⟨fun gd => dest_off small hit gd.1.2.1,(Option.some.inj eq).symm⟩
  | some v =>
    have target : (shift (board c) d).2=xy v := (dest_on small hit).symm
    have cap := Nat.mod_lt a (by decide : 0<24)
    rw [hit] at eq
    simp only at eq
    split at eq
    · rename_i old
      have iff := fun e => transfer_iff (c:=c) e target cap old
      split at eq
      · rename_i better
        split at eq
        · rename_i h
          let t := (root.lookup (a/24)).1
          have swap : board t=shift (board c) d := by
            have bt : (board t).2=advance (board c).2 d :=
              (congrArg xy h.1).trans target.symm
            have e := (check_sound full h.2).1
            unfold shift
            rw [← bt]
            exact Prod.ext e.2.2.2.1 rfl
          have edge : RealEdge 5 (board c) (shift (board c) d) :=
            swap ▸ (check_sound full h.2).1
          exact Or.inr ⟨⟨edge,(iff edge).mpr better⟩,a/24,swap,Option.some.inj eq⟩
        contradiction
      · rename_i bad
        exact Or.inl ⟨fun gd => bad ((iff gd.1).mp gd.2),(Option.some.inj eq).symm⟩
    contradiction


end Geo.Tiny
