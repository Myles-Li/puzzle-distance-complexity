-- SPDX-License-Identifier: MIT
import MDDigits
/-!
假设按长度逐行列出所有定长方向编码的核验结果。
空值表示不合格或填充错误，真与假分别表示经过与避开指定边。
每个编码的选择字段按其实际取值计数，含不满足阈值的全部拒绝分支。
-/
namespace MDBudget.Weighted
open Digits
abbrev Row := List (Option Bool)
abbrev Table := List Row

def tally : Row → Tally
  | [] => (0,0)
  | none::xs => tally xs
  | some true::xs => ((tally xs).1+1,(tally xs).2)
  | some false::xs => ((tally xs).1,(tally xs).2+1)

theorem volume (xs : Row) : (tally xs).1+(tally xs).2≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rcases x with _|(_|_) <;> simp only [tally,List.length_cons] <;> omega

def slots : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,w => slots k w+if k<w then 1 else 0

theorem amount (k w : Nat) : slots k w=if w≤k then w else k := by
  induction k with
  | zero => rw [slots];split <;> omega
  | succ k ih => rw [slots,ih];split <;> split <;> split <;> omega

def unit (B : Nat) (lhs : Bool) : Option Bool → Nat
  | none => 0
  | some true => if lhs then B else 1
  | some false => if lhs then 0 else B+1

def digit (B : Nat) (lhs : Bool) := if lhs then left B else right B

def rowVotes (B k r : Nat) (lhs : Bool) : Row → Nat
  | [] => 0
  | x::xs => slots k (unit B lhs x*r)+rowVotes B k r lhs xs

theorem row_count (B k r : Nat) (lhs : Bool) (xs : Row) (h : (B+1)*r≤k) :
    rowVotes B k r lhs xs=digit B lhs (tally xs)*r := by
  induction xs with
  | nil => cases lhs <;> simp [tally,rowVotes,digit,left,right]
  | cons x xs ih =>
    have g : unit B lhs x≤B+1 := by
      rcases x with _|(_|_) <;> cases lhs <;> simp [unit] <;> omega
    have t := Nat.le_trans (Nat.mul_le_mul_right r g) h
    rw [rowVotes,amount,if_pos t,ih,←Nat.add_mul]
    apply congrArg (fun m => m*r)
    rcases x with _|(_|_) <;> cases lhs <;>
      simp only [tally,digit,left,right,unit,if_true,if_false,Bool.false_eq_true,Nat.mul_succ] <;> omega

def base (L : Nat) := 4^L+1
def radix (L : Nat) := base L*base L
def bits (L : Nat) := 4*(L+1)*(L+1)
def width (L : Nat) := 2^bits L

theorem capacity (L : Nat) :
    radix L^(L+1)≤width L ∧ base L+1≤radix L ∧ 0<radix L := by
  have p : 0<4^L := Nat.pow_pos (by decide)
  have h : base L≤4^(L+1) := by rw [Nat.pow_succ,base]; omega
  have r : 2≤base L := by unfold base; omega
  have u := Nat.mul_le_mul_right (base L) r
  unfold width bits
  rw [Nat.pow_mul,Nat.pow_mul]
  have a := Nat.mul_le_mul h h
  rw [←Nat.mul_pow] at a
  exact ⟨Nat.pow_le_pow_left a _,by unfold radix; omega,by unfold radix; omega⟩

theorem room (L j : Nat) (t : j≤L) : (base L+1)*radix L^j≤width L := by
  obtain ⟨a,b,c⟩ := capacity L
  apply Nat.le_trans _ a
  rw [Nat.pow_succ,Nat.mul_comm _ (radix L)]
  exact Nat.mul_le_mul b (Nat.pow_le_pow_right c t)

def votes (L : Nat) (lhs : Bool) : Table → Nat
  | [] => 0
  | xs::xss => rowVotes (base L) (width L) (radix L^xss.length) lhs xs+votes L lhs xss

theorem evaluate (L : Nat) (lhs : Bool) (a : Table) (t : a.length≤L+1) :
    votes L lhs a=value (radix L) (digit (base L) lhs) (a.map tally) := by
  induction a with
  | nil => rfl
  | cons xs xss ih =>
    rw [List.length_cons] at t
    rw [votes,row_count _ _ _ _ _ (room L _ (by omega)),ih (by omega),
        List.map_cons,value,List.length_map]

def side (L : Nat) := 2^(L+1)*4^L*width L
def count (L : Nat) (a : Table) := votes L true a+(side L-votes L false a)

theorem length_ok (L : Nat) : L<2^(L+1) := by
  induction L with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem enough (L : Nat) : width L≤side L := by
  have u := Nat.mul_pos (Nat.pow_pos (a:=2) (n:=L+1) (by decide))
    (Nat.pow_pos (a:=4) (n:=L) (by decide))
  have s := Nat.mul_le_mul_right (width L) (show 1≤2^(L+1)*4^L from u)
  rw [Nat.one_mul] at s
  exact s

theorem permitted (a : Table) (L : Nat) (t : ∀ xs,xs∈a → xs.length=4^L) :
    ∀ z,z∈a.map tally → z.1+z.2<base L := by
  intro z m
  obtain ⟨xs,e,rfl⟩ := List.mem_map.mp m
  have u := volume xs
  rw [t _ e] at u
  exact Nat.lt_succ_of_le u

theorem fair (L : Nat) (a : Table) (s : a.length=L+1) (t : ∀ xs,xs∈a → xs.length=4^L) :
    side L<count L a ↔ first (a.map tally) := by
  have h := permitted a L t
  have x : votes L false a=value (radix L) (right (base L)) (a.map tally) :=
    evaluate L false a (Nat.le_of_eq s)
  have y : votes L true a=value (radix L) (left (base L)) (a.map tally) :=
    evaluate L true a (Nat.le_of_eq s)
  have w := limit (radix L) (right (base L)) (a.map tally)
    (fun z k => (low (base L) z (h z k)).2)
  rw [List.length_map,s] at w
  have b := Nat.le_trans (capacity L).1 (enough L)
  rw [count,x,y,←winning _ _ h]
  change _ ↔ value (radix L) (right (base L)) _ < value (radix L) (left (base L)) _
  omega

#print axioms capacity
#print axioms fair
end MDBudget.Weighted
