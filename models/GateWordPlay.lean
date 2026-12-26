-- SPDX-License-Identifier: MIT
-- 先从指定目标执行扰动字，再由所得状态执行复原字。只豁免非法的第一条带。
import GateWordBits
namespace SizeGate.Word
open Threshold
set_option maxHeartbeats 850000

structure Game (n : Nat) where
  State : Type
  home : State
  step : State → Move n → Option State
  done : State → Bool

namespace Game
variable {n b k U V : Nat} (M : Game n)

-- 第二个分量只计真实调用单步函数的次数，遇到非法步即停。
def walk (s : M.State) : Moves n → Option M.State × Nat
  | [] => (some s,0)
  | a::u =>
    match M.step s a with
    | none => (none,1)
    | some t =>
      let r := walk t u
      (r.1,r.2+1)

def play (s : M.State) (u : Moves n) := (M.walk s u).1

@[simp] theorem play_nil (s : M.State) : M.play s []=some s := by rw [play,walk]

theorem play_cons (s : M.State) (a : Move n) (u : Moves n) :
    M.play s (a::u)=(M.step s a).bind (fun t=>M.play t u) := by
  rw [play,walk]
  cases M.step s a <;> rfl

theorem play_join (s : M.State) (u v : Moves n) :
    M.play s (u++v)=(M.play s u).bind (fun t=>M.play t v) := by
  induction u generalizing s with
  | nil => rw [List.nil_append,play_nil]; rfl
  | cons a u ih =>
    rw [List.cons_append,play_cons,play_cons M s a u]
    cases M.step s a with
    | none => rfl
    | some t => exact ih t

theorem walk_cost (s : M.State) (u : Moves n) : (M.walk s u).2≤u.length := by
  induction u generalizing s with
  | nil => rw [walk]; exact Nat.le_refl _
  | cons a u ih =>
    rw [walk,List.length_cons]
    cases M.step s a with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some t => exact Nat.succ_le_succ (ih t)

-- 每一阶段先扫指令槽，再执行。分别记录解码槽数和实际步数。
structure Stage where
  out : Option M.State
  slots : Nat
  calls : Nat

def trial (b : Nat) (s : M.State) (u : Bits) : M.Stage :=
  let a := scan n b u
  match a.1 with
  | none => ⟨none,a.2,0⟩
  | some w =>
    let r := M.walk s w
    ⟨r.1,a.2,r.2⟩

theorem trial_cost (b : Nat) (s : M.State) (u : Bits) :
    (M.trial b s u).slots≤b ∧ (M.trial b s u).calls≤b := by
  unfold trial
  dsimp only
  cases e : (scan n b u).1 with
  | none => exact ⟨scan_cost _ _ _,Nat.zero_le _⟩
  | some w => exact ⟨scan_cost _ _ _,Nat.le_trans (M.walk_cost _ _)
      (read_back (n:=n) (b:=b) (w:=u) e).1⟩

theorem trial_iff (b : Nat) (s t : M.State) (u : Bits) :
    (M.trial b s u).out=some t ↔ ∃ w, w.length≤b ∧ pack w=u ∧ M.play s w=some t := by
  constructor
  · unfold trial
    dsimp only
    cases e : (scan n b u).1 with
    | none => intro h; contradiction
    | some w =>
      obtain ⟨a,d⟩ := read_back (n:=n) (b:=b) (w:=u) e
      exact fun h => ⟨w,a,d,h⟩
  rintro ⟨w,h,rfl,p⟩
  unfold trial
  rw [scan_pack w h]
  exact p

structure Report where
  accept : Bool
  slots : Nat
  calls : Nat
  -- 只有合法的两段指令都执行结束，才逐格比较目标。
  compared : Bool

def test (b k : Nat) (u v : Bits) : Report :=
  let x := M.trial b M.home u
  match x.out with
  | none => ⟨true,x.slots,x.calls,false⟩
  | some t =>
    let y := M.trial k t v
    match y.out with
    | none => ⟨false,x.slots+y.slots,x.calls+y.calls,false⟩
    | some z => ⟨M.done z,x.slots+y.slots,x.calls+y.calls,true⟩

theorem test_cost (b k : Nat) (u v : Bits) :
    (M.test b k u v).slots≤b+k ∧ (M.test b k u v).calls≤b+k := by
  have x := M.trial_cost b M.home u
  unfold test
  dsimp only
  cases (M.trial b M.home u).out with
  | none => exact ⟨Nat.le_trans x.1 (Nat.le_add_right _ _),Nat.le_trans x.2 (Nat.le_add_right _ _)⟩
  | some t =>
    have y := M.trial_cost k t v
    dsimp only
    cases (M.trial k t v).out <;> exact ⟨Nat.add_le_add x.1 y.1,Nat.add_le_add x.2 y.2⟩

theorem test_iff (b k : Nat) (u v : Bits) :
    (M.test b k u v).accept=true ↔ ∀ t, (M.trial b M.home u).out=some t →
      ∃ z, (M.trial k t v).out=some z ∧ M.done z=true := by
  unfold test
  dsimp only
  cases (M.trial b M.home u).out with
  | none => simp
  | some t =>
    simp only [Option.some.injEq,forall_eq']
    cases (M.trial k t v).out <;> simp

def Return (b k : Nat) : Prop :=
  ∀ u : Moves n, u.length≤b → ∀ t, M.play M.home u=some t →
    ∃ v : Moves n, v.length≤k ∧ ∃ z, M.play t v=some z ∧ M.done z=true

theorem binary_words (big : block n*b≤U) (wide : block n*k≤V) :
    M.Return b k ↔ ∀ u : Bits, u.length≤U →
      ∃ v : Bits, v.length≤V ∧ (M.test b k u v).accept=true := by
  constructor
  · intro h u _
    cases e : (M.trial b M.home u).out with
    | none => exact ⟨[],Nat.zero_le _,(M.test_iff _ _ _ _).mpr (by rw [e]; simp)⟩
    | some t =>
      obtain ⟨a,la,_,pa⟩ := (M.trial_iff _ _ _ _).mp e
      obtain ⟨v,lv,z,pz,hz⟩ := h a la t pa
      refine ⟨pack v,?_,(M.test_iff _ _ _ _).mpr ?_⟩
      · rw [pack_len]
        exact Nat.le_trans (Nat.mul_le_mul_left _ lv) wide
      intro y f
      have eq := Option.some.inj (f.symm.trans e)
      subst y
      exact ⟨z,(M.trial_iff _ _ _ _).mpr ⟨v,lv,rfl,pz⟩,hz⟩
  intro h u lu t pt
  have ok : (pack u).length≤U := by
    rw [pack_len]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lu) big
  obtain ⟨v,_,hv⟩ := h (pack u) ok
  obtain ⟨z,pz,hz⟩ := (M.test_iff _ _ _ _).mp hv t
    ((M.trial_iff _ _ _ _).mpr ⟨u,lu,rfl,pt⟩)
  obtain ⟨w,lw,_,pw⟩ := (M.trial_iff _ _ _ _).mp pz
  exact ⟨w,lw,z,pw,hz⟩

#print axioms binary_words
#print axioms test_cost
end Game
end SizeGate.Word
