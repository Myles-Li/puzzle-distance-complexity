-- SPDX-License-Identifier: MIT
-- 下游若使用稠密数组，可按下述地址存取。一个端口、一个门各自占一个槽。
import MDTableEvents
namespace MDGrid.Tables
open MDScene DirectedTRVB
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def number (x : Crossing N) := key (width N) (block N x)

theorem number_lt (x : Crossing N) : number N x < width N*width N :=
  key_lt (mark_inside N (mark N x))

theorem number_unique {x y : Crossing N} (eq : number N x=number N y) : x=y :=
  block_inj N (key_eq (mark_inside N (mark N x)) (mark_inside N (mark N y)) eq)

def channel (z : Crossing N × Bool) := width N + 2*number N z.1 + (if z.2 then 1 else 0)

theorem channel_unique {z t : Crossing N × Bool} (eq : channel N z=channel N t) : z=t := by
  rcases z with ⟨x,b⟩
  rcases t with ⟨y,c⟩
  apply Prod.ext
  · apply number_unique
    cases b <;> cases c <;> simp [channel] at eq ⊢ <;> omega
  change b=c
  cases b <;> cases c <;> simp [channel] at eq ⊢ <;> omega

def nodeKey : MDCalls.Node T C (Crossing N) → Nat
  | .inl t => tapIndex N t
  | .inr (.inl c) => clockIndex N c
  | .inr (.inr x) => gates N + number N x

theorem node_unique {u v : MDCalls.Node T C (Crossing N)} (eq : nodeKey N u=nodeKey N v) : u=v := by
  rcases u with (s | c | x) <;> rcases v with (t | d | y) <;> simp only [nodeKey] at eq
  · exact congrArg Sum.inl (tap_inj N eq)
  · have a := tap_lt N s; have b := clock_lo N d; omega
  · have a := tap_lt N s; unfold gates at eq; omega
  · have a := tap_lt N t; have b := clock_lo N c; omega
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (clock_inj N eq)
  · have a := clock_lt N c; omega
  · have a := tap_lt N t; unfold gates at eq; omega
  · have a := clock_lt N d; omega
  exact congrArg (fun z => Sum.inr (Sum.inr z)) (number_unique N (Nat.add_left_cancel eq))

def wideKey : WidePin N → Nat
  | none => row N none
  | some (.inl i) => row N (some i)
  | some (.inr z) => channel N z

theorem options (i : WidePin N) : (∃ j, i=low j) ∨ (∃ z, i=cross z) := by
  rcases i with _|(v|z)
  · exact .inl ⟨none,rfl⟩
  · exact .inl ⟨some v,rfl⟩
  exact .inr ⟨z,rfl⟩

theorem low_key (i : Pin T C) : wideKey N (low i)=row N i := by cases i <;> rfl
theorem cross_key (z) : wideKey N (cross z)=channel N z := rfl

theorem wide_unique {i j : WidePin N} (eq : wideKey N i=wideKey N j) : i=j := by
  rcases options N i with ⟨i,rfl⟩|⟨x,rfl⟩ <;>
    rcases options N j with ⟨j,rfl⟩|⟨y,rfl⟩ <;> simp only [low_key,cross_key] at eq
  · exact congrArg low (row_inj N eq)
  · have a := row_lt N i; unfold channel at eq; omega
  · have a := row_lt N j; unfold channel at eq; omega
  exact congrArg cross (channel_unique N eq)

abbrev Slot := Fin ((layout N).n*(layout N).n)

theorem room : width N + 2*(width N*width N) ≤ (layout N).n*(layout N).n := by
  change _ ≤ (17*width N+55)*(17*width N+55)
  rw [area_formula]
  have a := Nat.zero_le (width N*width N)
  omega

def wideSlot (i : WidePin N) : Slot N :=
  ⟨wideKey N i, by
    have u := room N
    have h := Nat.zero_le (width N*width N)
    rcases options N i with ⟨i,rfl⟩|⟨x,rfl⟩
    · rw [low_key]; have a := row_lt N i; omega
    rw [cross_key,channel]
    have a := number_lt N x.1
    split <;> omega⟩

def nodeSlot (u : MDCalls.Node T C (Crossing N)) : Slot N :=
  ⟨nodeKey N u, by
    have a := room N
    have h := Nat.zero_le (width N*width N)
    have k : gates N < width N := by rw [width]; omega
    rcases u with (t | c | x) <;> simp only [nodeKey]
    · have b := tap_lt N t; unfold gates at k; omega
    · have b := clock_lt N c; omega
    have b := number_lt N x; omega⟩

theorem wide_slot {i j} (e : wideSlot N i=wideSlot N j) : i=j :=
  wide_unique N (congrArg Fin.val e)
theorem node_slot {i j} (e : nodeSlot N i=nodeSlot N j) : i=j :=
  node_unique N (congrArg Fin.val e)

end MDGrid.Tables
#print axioms MDGrid.Tables.node_slot
#print axioms MDGrid.Tables.wide_slot
