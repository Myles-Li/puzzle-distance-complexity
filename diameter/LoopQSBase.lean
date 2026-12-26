-- SPDX-License-Identifier: MIT
-- 每对附加列压成一列正负关联数，次列填零；原固定边仍按无向关联位编码。
import UncertainBits
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool} {n : Int}

abbrev Signal := Int → Int
def lamp (s : Slot) (v : Int) : Int := bit v s

def headL (G : Net I) (x : I → Bool) (i : I) : Slot :=
  if x i then (G.dest i false,G.dest i false) else (G.pin i,G.dest i false)
def headR (G : Net I) (x : I → Bool) (i : I) : Slot :=
  if x i then (G.pin i,G.dest i true) else (G.dest i true,G.dest i true)
def signedLamp (G : Net I) (x : I → Bool) (i : I) (v : Int) :=
  bit v (G.headL x i) - bit v (G.headR x i)

def signedAdd (G : Net I) (x : I → Bool) : List I → List Signal
  | [] => []
  | i::l => G.signedLamp x i :: zeroVec :: G.signedAdd x l

def signedCols (G : Net I) (x : I → Bool) := G.core.map lamp ++ G.signedAdd x G.ids

def signalAt : List Signal → Nat → Signal
  | [],_ => zeroVec
  | v::_,0 => v
  | _::l,j+1 => signalAt l j

def signedVec (G : Net I) (x : I → Bool) (n v c : Int) : Int :=
  signalAt (G.signedCols x) (c%n).toNat v

theorem twin_heads (G : Net I) (x : I → Bool) (i : I) :
    G.twin x i=[G.headL x i,G.headR x i] := by
  cases e : x i <;> simp [twin,headL,headR,e]

theorem signedAdd_len (G : Net I) (x : I → Bool) (l : List I) :
    (G.signedAdd x l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [signedAdd,List.length_cons,ih]; omega

theorem signedCols_len (G : Net I) (x : I → Bool) :
    (G.signedCols x).length=G.size := by
  rw [signedCols,List.length_append,List.length_map,signedAdd_len,size]

theorem signalAt_off {l : List Signal} {k : Nat} (ge : l.length≤k) :
    signalAt l k=zeroVec := by
  induction l generalizing k with
  | nil => rfl
  | cons v l ih =>
    cases k with
    | zero => simp at ge
    | succ k => exact ih (by rw [List.length_cons] at ge; omega)

theorem signed_period (G : Net I) (x : I → Bool) (n v : Int) :
    periodic n (G.signedVec x n v) := by
  intro c
  simp [signedVec,Int.emod_emod]

theorem signed_off (G : Net I) (x : I → Bool) (hn : 0<n) (v c : Int)
    (ha : avoid n c (indices G.size)) : G.signedVec x n v c=0 := by
  have h := Int.emod_nonneg c (show n≠0 by omega)
  have e := Int.toNat_of_nonneg h
  have stop : ¬ c%n < (G.size : Int) := by
    intro lt
    exact ha _ ((indices_mem _ _).mpr ⟨h,lt⟩) (Int.emod_emod _ _).symm
  rw [signedVec,signalAt_off (by rw [signedCols_len]; omega)]
  rfl

theorem signalAt_cases (l : List Signal) (k : Nat) :
    signalAt l k=zeroVec ∨ signalAt l k∈l := by
  induction l generalizing k with
  | nil => exact .inl rfl
  | cons s l ih =>
    cases k with
    | zero => exact .inr (List.mem_cons_self _ _)
    | succ k => exact (ih k).imp id (List.mem_cons_of_mem _)

theorem signedAdd_cases {l : List I} {s : Signal} (m : s∈G.signedAdd x l) :
    s=zeroVec ∨ ∃ i, s=G.signedLamp x i := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    rw [signedAdd,List.mem_cons,List.mem_cons] at m
    rcases m with h|h|h
    · exact .inr ⟨i,h⟩
    · exact .inl h
    exact ih h

theorem signed_cases (G : Net I) (x : I → Bool) (k : Nat) :
    signalAt (G.signedCols x) k=zeroVec ∨
    (∃ s, signalAt (G.signedCols x) k=lamp s) ∨
    ∃ i, signalAt (G.signedCols x) k=G.signedLamp x i := by
  rcases signalAt_cases (G.signedCols x) k with h|h
  · exact .inl h
  rcases mem_cat.mp h with a|a
  · obtain ⟨s,_,e⟩ := List.mem_map.mp a
    exact .inr (.inl ⟨s,e.symm⟩)
  exact (signedAdd_cases a).imp id Or.inr

theorem signed_bound (G : Net I) (x : I → Bool) (n v c : Int) :
    -1≤G.signedVec x n v c ∧ G.signedVec x n v c≤1 := by
  unfold signedVec
  rcases signed_cases G x (c%n).toNat with h|⟨s,h⟩|⟨i,h⟩
  · rw [h,zeroVec]; decide
  · rw [h,lamp]
    have u := binary_bit v s
    omega
  rw [h,signedLamp]
  have u := binary_bit v (G.headL x i)
  have w := binary_bit v (G.headR x i)
  omega

end LoopLock.Family.Net
#print axioms LoopLock.Family.Net.signed_bound
#print axioms LoopLock.Family.Net.signed_period
#print axioms LoopLock.Family.Net.signed_off

