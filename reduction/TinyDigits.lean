-- SPDX-License-Identifier: MIT
import GeoForced

/-!
5×5 有限实例的定长整数证书。第零位是空格位置，第一至二十四位
依次是数字 1 至 24 的位置。每位用基数 32 表示，格号从零按行排列。
核验逐步交换，两个不变的数字区间用除法与余数各核验一次。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 750000

def xy (p : Nat) : XY := ((p/5 : Nat)+1,(p%5 : Nat)+1)
def digit (c i : Nat) : Nat := c/32^i%32
def board (c : Nat) : Normal 5 :=
  (fun i => xy (digit (c/32) i.val), xy (c%32))

theorem xy_inj {p q : Nat} (eq : xy p=xy q) : p=q := by
  simp only [xy,Prod.mk.injEq] at eq
  omega

theorem digit_ident (m c d : Nat) (top : c/32^m=d/32^m)
    (agree : ∀ j, j<m → digit c j=digit d j) : c=d := by
  induction m with
  | zero => simpa using top
  | succ m ih =>
    apply ih _ (fun j h => agree j (by omega))
    have a := agree m (by omega)
    unfold digit at a
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at top
    omega

theorem board_inj {c d : Nat} (hc : c < 32^25) (hd : d < 32^25)
    (eq : board c=board d) : c=d := by
  have b : c%32=d%32 := xy_inj (congrArg Prod.snd eq)
  have id : c/32=d/32 := by
    apply digit_ident 24
    · rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
      exact (Nat.div_eq_of_lt hc).trans (Nat.div_eq_of_lt hd).symm
    intro i hi
    exact xy_inj (congrFun (congrArg Prod.fst eq) ⟨i,hi⟩)
  omega

theorem digit_rest {c d i j : Nat} (lo : c%32^i=d%32^i)
    (hi : c/32^(i+1)=d/32^(i+1)) (ne : j≠i) :
    digit c j=digit d j := by
  unfold digit
  by_cases h : j<i
  · have dv := Nat.pow_dvd_pow 32 (show j+1≤i by omega)
    rw [Nat.pow_succ] at dv
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
        ← Nat.mod_mod_of_dvd c dv,← Nat.mod_mod_of_dvd d dv, lo]
  · have add : j=i+1+(j-(i+1)) := by omega
    rw [add,Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,hi]

def adjacent (p q : Nat) : Bool :=
  decide ((p/5=q/5 ∧ (p%5+1=q%5 ∨ q%5+1=p%5)) ∨
          (p%5=q%5 ∧ (p/5+1=q/5 ∨ q/5+1=p/5)))

theorem adjacent_sound {p q : Nat} (h : adjacent p q=true) : Adj (xy p) (xy q) := by
  simp only [adjacent,decide_eq_true_eq] at h
  simp only [Adj,xy]
  omega

def check (c d i : Nat) : Bool :=
  decide (i<24 ∧ c/32%32^i=d/32%32^i ∧ c/32/32^(i+1)=d/32/32^(i+1) ∧
          digit (c/32) i=d%32 ∧ digit (d/32) i=c%32) && adjacent (c%32) (d%32)

theorem check_sound {c d i : Nat} (ok : Belt.Solid 5 (board c)) (h : check c d i=true) :
    RealEdge 5 (board c) (board d) ∧ Belt.Solid 5 (board d) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨cap,lo,hi,old,new⟩,adj⟩ := h
  let t : Number 5 := ⟨i,cap⟩
  have hit : (board c).1 t=(board d).2 := congrArg xy old
  have land : (board d).1 t=(board c).2 := congrArg xy new
  have good := hit ▸ ok.1.labeled t
  have p := ok.take (s := (board d).2) good (adjacent_sound adj)
  have swap : Belt.next (board c) (board d).2=board d := by
    refine Prod.ext ?_ rfl
    funext j
    change (if (board c).1 j=(board d).2 then (board c).2 else (board c).1 j)=(board d).1 j
    by_cases same : j=t
    · rw [same,if_pos hit,land]
    have off : (board c).1 j≠(board d).2 := fun e => same (ok.1.unique _ _ (e.trans hit.symm))
    rw [if_neg off]
    exact congrArg xy (digit_rest lo hi (show j.val≠i from fun e => same (Fin.ext e)))
  rwa [swap] at p


end Geo.Tiny
