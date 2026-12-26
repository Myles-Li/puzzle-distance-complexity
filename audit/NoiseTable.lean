-- SPDX-License-Identifier: MIT
-- 对任意判定程序统一构造数表。没有调用选择公理去挑选一个可能不可计算的解码器。
import NoiseArithmetic
set_option maxHeartbeats 1200000
namespace CubicNoise

def table (V : Language) (n : Nat) :=
  let m := lengthOf n
  let x := decode n
  if side m x=n then
    if V (word m x) then budget m x-1 else budget m x+1
  else n^3

theorem envelope (V : Language) (n : Nat) :
    n^3≤table V n ∧ table V n≤n^3+n^2 := by
  dsimp only [table]
  split
  · rename_i e
    have h := interior (lengthOf n) (decode n)
    rw [e] at h
    split <;>omega
  exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩

theorem strict (V : Language) (i j : Nat) (lt : i<j) : table V i<table V j := by
  have up := (envelope V i).2
  have down := (envelope V j).1
  have cross := jump i
  have above := Nat.pow_le_pow_left (show i+1≤j from lt) 3
  omega

theorem payload_eq {m : Nat} {x y : Stream} (h : word m x=word m y) :
    payload m x=payload m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [word,word,List.cons.injEq] at h
    rw [payload,payload,input,input,h.1,ih h.2]

theorem realizes (V : Language) (m : Nat) (x : Stream) :
    table V (side m x)≤budget m x ↔ V (word m x)=true := by
  let y := decode (side m x)
  have exactWord : word m y=word m x := decode_word _ _
  have e := payload_eq exactWord
  have same : side m y=side m x := by rw [side,side,e]
  have sameK : budget m y=budget m x := by rw [budget,budget,e]
  dsimp only [table]
  rw [length_recover]
  change (if side m y=side m x then _ else _)≤_ ↔ _
  rw [if_pos same,exactWord,sameK]
  cases V (word m x) <;>simp <;>omega

end CubicNoise
#print axioms CubicNoise.strict
#print axioms CubicNoise.realizes
