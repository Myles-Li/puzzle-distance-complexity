-- SPDX-License-Identifier: MIT
-- 真实表使用的按行过滤 Hamming。编码字之间距离乘以 2d，离任一编码字少于 2d 的其他点均可直接满足。
import LoopQMiddle
import LoopQHam
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}
open ThreeWay (ham)

theorem hamming_eq (x y : Guard.Word q) : hamming x y=ham (ids q) x y :=
  Guard.hamming_eq x y

theorem ham_pack (d : Nat) (x z : Guard.Word q) :
    ham (ids (dim q d)) (pack d x) (pack d z)=2*d*ham (ids q) x z := by
  rw [←hamming_eq,←hamming_eq,distances]

theorem ham_center (d : Nat) (x : Guard.Word q) (b : Bool) :
    ham (ids (dim q d)) (pack d x) (fun _ => b)=d*q := by
  rw [←hamming_eq,central]

theorem ham_min (d : Nat) {x z : Guard.Word q} (ne : x≠z) :
    2*d≤ham (ids (dim q d)) (pack d x) (pack d z) := by
  rw [ham_pack]
  simpa using Nat.mul_le_mul_left (2*d) (Guard.ham_pos ne)

theorem separated (hd : 1≤d) {y w : Guard.Word (dim q d)}
    (my : Matches y) (mw : Matches w) (ne : y≠w) : 2*d≤ham (ids (dim q d)) y w := by
  have m := (matches_iff hd y).mp my
  have n := (matches_iff hd w).mp mw
  have out : read y≠read w := fun e => ne (m.trans ((congrArg (pack d) e).trans n.symm))
  have t := ham_min d out
  rw [←m,←n] at t
  exact t

theorem bad_separated {cs : Raw} (hd : 1≤d) {y w : Guard.Word (dim q d)}
    (my : ¬Accept (wrap cs q d) y) (mw : ¬Accept (wrap cs q d) w) (ne : y≠w) :
    2*d≤ham (ids (dim q d)) y w :=
  separated hd ((matches_iff hd y).mpr ((bad_iff cs hd y).mp my).1)
      ((matches_iff hd w).mpr ((bad_iff cs hd w).mp mw).1) ne

theorem bad_center {cs : Raw} (hd : 1≤d) {y : Guard.Word (dim q d)}
    (my : ¬Accept (wrap cs q d) y) (b : Bool) :
    ham (ids (dim q d)) y (fun _ => b)=d*q := by
  rw [←hamming_eq]
  exact center_only hd ((matches_iff hd y).mpr ((bad_iff cs hd y).mp my).1) b

theorem easy_away (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) (b : Bool)
    (far : ham (ids (dim q d)) y (fun _ => b)≠d*q) :
    (∀ i : Fin (dim q d), freeWitness cs y i.val=y i) ∧
      Valid (wrap cs q d) (freeWitness cs y) :=
  off_layer cs hd y b (by rw [hamming_eq]; exact far)

theorem easy_near (cs : Raw) (hd : 1≤d) (x : Guard.Word q) (y : Guard.Word (dim q d))
    (ne : pack d x≠y) (near : ham (ids (dim q d)) (pack d x) y<2*d) :
    (∀ i : Fin (dim q d), freeWitness cs y i.val=y i) ∧
      Valid (wrap cs q d) (freeWitness cs y) :=
  automatic cs hd y (fun h => Nat.not_lt.mpr (separated hd (pack_matches hd x) h ne) near)

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.ham_pack
#print axioms LoopLock.Quant.Middle.bad_separated
#print axioms LoopLock.Quant.Middle.bad_center
#print axioms LoopLock.Quant.Middle.easy_away
#print axioms LoopLock.Quant.Middle.easy_near

