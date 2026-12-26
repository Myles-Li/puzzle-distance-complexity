-- SPDX-License-Identifier: MIT
-- 量词带是任意有限比特串。每条指令含两个方向位和固定宽度的零基线号。
-- 滑块保留线号零，循环推用它选择行或列。最后一条残缺或线号溢出均为非法。
import PuzzleSizes
namespace SizeGate.Word
open Threshold
set_option maxHeartbeats 850000

abbrev Move (n : Nat) := Bool × Bool × Fin n
abbrev Moves (n : Nat) := List (Move n)

def block (n : Nat) := width n+2

variable {n b k : Nat}

def pack : Moves n → Bits
  | [] => []
  | (a,d,j)::u => a::d::(put (width n) j.val ++ pack u)

theorem pack_len (u : Moves n) : (pack u).length=block n*u.length := by
  induction u with
  | nil => simp [pack]
  | cons m u ih =>
    rcases m with ⟨a,d,j⟩
    rw [pack,List.length_cons,List.length_cons,List.length_append,put_len,ih,
        List.length_cons,Nat.mul_succ]
    unfold block
    omega

-- 解析结果与实际读过的指令槽数同时返回。空词不消耗一步。
def scan (n : Nat) : Nat → Bits → Option (Moves n) × Nat
  | _, [] => (some [],0)
  | 0, _::_ => (none,0)
  | _+1, [_] => (none,1)
  | b+1, a::d::z =>
    let xs := z.take (width n)
    let j := value xs
    if h : xs.length=width n ∧ j<n then
      let r := scan n b (z.drop (width n))
      (r.1.map (fun w => (a,d,⟨j,h.2⟩)::w),r.2+1)
    else (none,1)

def decode (n b : Nat) (u : Bits) := (scan n b u).1

theorem scan_cost (n b : Nat) (w : Bits) : (scan n b w).2≤b := by
  induction b generalizing w with
  | zero => cases w <;> simp [scan]
  | succ b ih =>
    match w with
    | [] => simp [scan]
    | [_] => simp [scan]
    | a::d::z =>
      rw [scan]
      dsimp only
      split
      · exact Nat.succ_le_succ (ih _)
      simp

theorem split_at (xs ys : Bits) : (xs++ys).take xs.length=xs ∧
    (xs++ys).drop xs.length=ys := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.take,List.drop,ih.1,ih.2]

theorem scan_pack (u : Moves n) (lim : u.length≤b) :
    scan n b (pack u)=(some u,u.length) := by
  induction u generalizing b with
  | nil => simp [pack,scan]
  | cons a u ih =>
    obtain ⟨a,d,j⟩ := a
    cases b with
    | zero => simp at lim
    | succ b =>
      have z := split_at (put (width n) j.val) (pack u)
      rw [put_len] at z
      have ok := put_ok (width n) j.val (Nat.lt_trans j.isLt (in_width n))
      rw [pack,scan]
      dsimp only
      simp only [z.1,z.2,put_len,ok,ih (Nat.le_of_succ_le_succ lim),
        j.isLt,and_self,dif_pos,Option.map,List.length_cons]
      rfl

-- 解码成功当且仅当整条带都是合规指令，且条数没有超过预算。
theorem read_back {w : Bits} {u : Moves n} (h : decode n b w=some u) :
    u.length≤b ∧ pack u=w := by
  induction b generalizing w u with
  | zero =>
    cases w with
    | nil => simp [decode,scan] at h; subst u; exact ⟨Nat.le_refl _,rfl⟩
    | cons => simp [decode,scan] at h
  | succ b ih =>
    match w with
    | [] =>
      simp [decode,scan] at h
      subst u
      exact ⟨Nat.zero_le _,rfl⟩
    | [_] => simp [decode,scan] at h
    | a::d::z =>
      unfold decode at h
      rw [scan] at h
      dsimp only at h
      split at h
      · rename_i ht
        cases r : (scan n b (z.drop (width n))).1 with
        | none => simp [r] at h
        | some v =>
          obtain ⟨lim,eq⟩ := ih (w:=z.drop (width n)) r
          simp only [r,Option.map,Option.some.injEq] at h
          subst u
          refine ⟨Nat.succ_le_succ lim,?_⟩
          have put' := put_value (z.take (width n))
          rw [ht.1] at put'
          rw [pack,eq,put',List.take_append_drop]
      contradiction

theorem decode_iff {w : Bits} {u : Moves n} :
    decode n b w=some u ↔ u.length≤b ∧ pack u=w := by
  refine ⟨read_back,?_⟩
  rintro ⟨h,rfl⟩
  rw [decode,scan_pack u h]

#print axioms scan_cost
#print axioms decode_iff
end SizeGate.Word
