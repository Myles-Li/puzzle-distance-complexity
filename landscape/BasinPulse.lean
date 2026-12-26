/-
SPDX-License-Identifier: MIT
每个单位位移用四种方向之一。每段的末单位另带“接上前段”或“另起一个圈”的标志。
总共只需十二个字符，以下用十六进制编码，允许高位留空。
-/
import BasinRoots
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Ink
set_option maxHeartbeats 1100000

inductive Dir where
  | up | down | left | right
  deriving DecidableEq

def advance (z : XY) : Dir → XY
  | .up => (z.1-1,z.2)
  | .down => (z.1+1,z.2)
  | .left => (z.1,z.2-1)
  | .right => (z.1,z.2+1)

def go (z : XY) : List Dir → XY
  | [] => z
  | d::w => go (advance z d) w

theorem route (z v : XY) : ∃ w : List Dir, w.length=md z v ∧ go z w=v := by
  generalize eq : md z v=k
  induction k generalizing z with
  | zero =>
    have e : z=v := by unfold md at eq; exact Prod.ext (by omega) (by omega)
    exact ⟨[],rfl,e⟩
  | succ k ih =>
    have first : ∃ d, md (advance z d) v=k := by
      by_cases lt : z.1<v.1
      · exact ⟨.down,by simp only [advance,md] at *; omega⟩
      by_cases gt : v.1<z.1
      · exact ⟨.up,by simp only [advance,md] at *; omega⟩
      by_cases right : z.2<v.2
      · exact ⟨.right,by simp only [advance,md] at *; omega⟩
      exact ⟨.left,by simp only [advance,md] at *; omega⟩
    obtain ⟨d,step⟩ := first
    obtain ⟨w,len,walk⟩ := ih _ step
    exact ⟨d::w,by simp [len],walk⟩

abbrev Pulse := Dir × Option Bool

def tag (flag : Bool) : List Dir → List Pulse
  | [] => []
  | [d] => [(d,some flag)]
  | d::e::w => (d,none)::tag flag (e::w)

theorem tag_len (flag : Bool) (w : List Dir) : (tag flag w).length=w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    cases w with
    | nil => rfl
    | cons e w => rw [tag,List.length_cons,List.length_cons,ih]

theorem tag_unique {u v : List Dir} {a b : Bool} {x y : List Pulse}
    (hu : 0<u.length) (hv : 0<v.length)
    (same : tag a u++x=tag b v++y) : u=v ∧ a=b ∧ x=y := by
  induction u generalizing v with
  | nil => contradiction
  | cons d u ih =>
    cases v with
    | nil => contradiction
    | cons e v =>
      cases u <;> cases v
      · simpa [tag,and_assoc] using same
      · simp [tag] at same
      · simp [tag] at same
      rw [tag,tag,List.cons_append,List.cons_append,List.cons.injEq] at same
      obtain ⟨eq,flag,tail⟩ := ih (Nat.succ_pos _) (by simp) same.2
      have de : d=e := congrArg Prod.fst same.1
      exact ⟨by rw [de,eq],flag,tail⟩


def dc : Dir → Nat | .up => 0 | .down => 1 | .left => 2 | .right => 3
def bc : Option Bool → Nat | none => 0 | some false => 1 | some true => 2
def digit (p : Pulse) := dc p.1+4*bc p.2

theorem dc_small (d : Dir) : dc d<4 := by cases d <;> decide
theorem bc_small (a : Option Bool) : bc a<3 := by
  cases a with
  | none => decide
  | some b => cases b <;> decide
theorem digit_small (p : Pulse) : digit p<16 := by
  have := dc_small p.1
  have := bc_small p.2
  unfold digit
  omega

theorem digit_inj {a b : Pulse} (eq : digit a=digit b) : a=b := by
  have p := dc_small a.1
  have q := dc_small b.1
  unfold digit at eq
  have x : dc a.1=dc b.1 := by omega
  have y : bc a.2=bc b.2 := by omega
  apply Prod.ext
  · generalize a.fst=u, b.fst=v at x ⊢
    cases u <;> cases v <;> simp_all [dc]
  generalize a.snd=u, b.snd=v at y ⊢
  clear x
  cases u <;> cases v <;> simp [bc] at *
  all_goals first | (rename_i d; cases d <;> first | contradiction | rfl) | skip
  all_goals rename_i c d; cases c <;> cases d <;> first | contradiction | rfl

def encode : List Pulse → Nat
  | [] => 0
  | p::w => digit p+16*encode w

theorem encode_bound (w : List Pulse) : encode w < 16^w.length := by
  induction w with
  | nil => decide
  | cons p w ih =>
    have h := digit_small p
    rw [encode,List.length_cons,Nat.pow_succ]
    omega

theorem encode_inj {u v : List Pulse} (len : u.length=v.length)
    (eq : encode u=encode v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons p u ih =>
    cases v with
    | nil => simp at len
    | cons q v =>
      rw [encode,encode] at eq
      have := digit_small p
      have := digit_small q
      simp only [List.length_cons] at len
      rw [digit_inj (show digit p=digit q by omega),ih (v:=v) (by omega) (by omega)]

end Geo.Basin.Ink
