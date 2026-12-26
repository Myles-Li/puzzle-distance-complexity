/-
SPDX-License-Identifier: MIT
整盘的两轴逆序上界。取四窄条，每条至少 n²/10 牌。
每轴指定两对窄条，同对的主坐标次序不变，行内反读也无影响。
-/
import OmittedPairs
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1500000
variable {n p : Nat}

def base (n : Nat) (v side : Bool) :=
  if v then (if side then 6*(n/8) else 0) else (if side then 4*(n/8) else 2*(n/8))

def origin (n : Nat) (v side second : Bool) :=
  base n v side + (if second then n/8 else 0) + 1

def group (n p : Nat) (v side second : Bool) (i : Tile n) :=
  strip (start n) v ((origin n v side second:Int)+1) (n/8-2) i && !exception p i

theorem group_many (h : Size n p) (v side second : Bool) :
    n*n ≤ 10*num (labels n) (group n p v side second) := by
  have hn := h.large
  have hp := h.bands
  have hm := h.mult
  let f := strip (start n) v ((origin n v side second:Int)+1) (n/8-2)
  have broad := strip_floor (start_ok (n:=n) (by omega)) (labels_distinct n)
    (labels_size (by omega)) v (origin n v side second) (n/8-2) (by
      cases v <;> cases side <;> cases second <;> simp [origin,base] <;> omega)
  have part : num (labels n) f ≤ num (labels n) (group n p v side second) +
      num (labels n) (exception p) := by
    apply num_cover
    intro i _ hi
    by_cases bad : exception p i=true
    · exact Or.inr bad
    · exact Or.inl (by simp [group,bad]; exact hi)
  have few := exceptional h
  have spare := Nat.mul_le_mul_left n (show 10*(3*p+1)+21 ≤ 2*(n/8) by omega)
  rw [Nat.mul_add,Nat.mul_left_comm n 10,Nat.mul_left_comm n 2,Nat.mul_comm n 21] at spare
  have width := congrArg (fun z => n*z) (show n/8-2+2=n/8 by omega)
  dsimp only at width
  rw [Nat.mul_add,Nat.mul_comm n 2] at width
  have total := congrArg (fun z => n*z) (show 8*(n/8)=n by omega)
  dsimp only at total
  rw [Nat.mul_left_comm n 8] at total
  dsimp only [f] at part
  omega

theorem group_span (h : Size n p) {v side second : Bool} {i : Tile n}
    (hi : group n p v side second i=true) :
    (base n v side:Int) + (if second then (n:Int)/8 else 0) + 2 ≤ mainAxis v i.val ∧
    mainAxis v i.val < (base n v side:Int) + (if second then (n:Int)/8 else 0) + (n:Int)/8 ∧
    special p i.val.1=false := by
  have hn := h.large
  simp [group,strip,origin,start,exception] at hi
  refine ⟨?_,?_,hi.2⟩
  all_goals
    cases second <;> simp at hi ⊢ <;> omega

theorem group_distinct (h : Size n p) (v : Bool) (i : Tile n) :
    bit (group n p v false false) i + bit (group n p v false true) i +
    bit (group n p v true false) i + bit (group n p v true true) i ≤ 1 := by
  have hn := h.large
  have a := @group_span n p h v false false i
  have b := @group_span n p h v false true i
  have c := @group_span n p h v true false i
  have d := @group_span n p h v true true i
  unfold bit
  cases ea : group n p v false false i <;> cases eb : group n p v false true i <;>
    cases ec : group n p v true false i <;> cases ed : group n p v true true i <;>
    simp [ea,eb,ec,ed] at a b c d ⊢
  all_goals
    cases v <;> simp [base] at * <;> omega

theorem increasing (h : Size n p) {v side : Bool} {i j : Tile n}
    (a : group n p v side false i=true) (b : group n p v side true j=true) :
    mainAxis v i.val < mainAxis v j.val ∧
    mainAxis v ((goal n p).1 i) < mainAxis v ((goal n p).1 j) := by
  have hm := h.mult
  have si := group_span h a
  have sj := group_span h b
  have pi := si.2.2
  have pj := sj.2.2
  cases v <;> cases side <;>
    simp [base,mainAxis] at si sj <;>
    simp [goal,send,pi,pj,mainAxis,tau,sigma]
  all_goals
    repeat' first | omega | split

theorem same_order (h : Size n p) (v rev side : Bool) (i j : Tile n)
    (a : group n p v side false i=true) (b : group n p v side true j=true) :
    pairFee (keys n v rev (start n)) (keys n v rev (goal n p)) i j=0 := by
  have f := increasing h a b
  have e := rank_lt v rev i.property.1 j.property.1 f.1
  have g := rank_lt v rev ((goal_ok h).labeled i) ((goal_ok h).labeled j) f.2
  unfold pairFee keys disagree
  change (if (rank n v rev i.val < rank n v rev j.val ∧ _) ∨
    (rank n v rev j.val < rank n v rev i.val ∧ _) then 1 else 0) = 0
  split <;> omega

theorem low_read (h : Size n p) (v rev : Bool) :
    50*inv (keys n v rev (start n)) (keys n v rev (goal n p)) (labels n) ≤ 24*(n*n*n*n) := by
  have hn := h.large
  have bound := omitted_pairs _ _ _ _ _ _ (labels n) (group_distinct h v)
    (same_order h v rev false) (same_order h v rev true)
  have cut (s : Bool) := Nat.mul_le_mul (group_many h v s false) (group_many h v s true)
  have norm (s : Bool) : n*n*n*n ≤
      100*(num (labels n) (group n p v s false)*num (labels n) (group n p v s true)) := by
    have z := cut s
    rw [Nat.mul_assoc 10,Nat.mul_left_comm _ 10,←Nat.mul_assoc (n*n)] at z
    omega
  have m := show (labels n).length ≤ n*n by have := labels_size (n:=n) (by omega); omega
  have cap := Nat.mul_le_mul m m
  rw [←Nat.mul_assoc (n*n)] at cap
  have a := norm false
  have b := norm true
  omega

theorem low_inverse (h : Size n p) (v : Bool) :
    50*inversions n (labels n) (goal n p) v (start n) ≤ 24*(n*n*n*n) := by
  have a := low_read h v false
  have b := low_read h v true
  unfold inversions
  omega

#print axioms group_many
#print axioms increasing
#print axioms low_inverse
end OptimalSearch.Sliding.Hard
