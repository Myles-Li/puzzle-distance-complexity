-- SPDX-License-Identifier: MIT
import BeltOrder
/-!
把 0 到 q!−1 一一映为槽位表。首槽取余，余下槽位递归地跳过首槽。
-/
open ClearRows OptimalSearch Parking
namespace Belt

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.lt_succ_self _
  | succ n ih => exact Nat.mul_pos (by omega) ih

def skipRank (p i : Nat) := if i < p then i else i+1

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | q+1,k => (k%(q+1)) :: (digits q (k/(q+1))).map (skipRank (k%(q+1)))

theorem digits_length (q k : Nat) : (digits q k).length = q := by
  induction q generalizing k with
  | zero => rfl
  | succ q ih => simp [digits,ih]

theorem digits_lt (q k : Nat) : ∀ i, i ∈ digits q k → i < q := by
  induction q generalizing k with
  | zero => simp [digits]
  | succ q ih =>
    intro i m
    rw [digits] at m
    rcases List.mem_cons.mp m with rfl|n
    · exact Nat.mod_lt _ (by omega)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp n
    have := ih _ j hj
    unfold skipRank
    split <;> omega

theorem skip_inj (p : Nat) {i j : Nat} (e : skipRank p i = skipRank p j) : i=j := by
  unfold skipRank at e
  split at e <;> split at e <;> omega

theorem map_distinct {A B : Type} (f : A → B) (inj : ∀ a b, f a = f b → a=b)
    {xs : List A} (h : Distinct xs) : Distinct (xs.map f) := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    rw [List.map_cons,Distinct]
    refine ⟨?_,ih h.2⟩
    intro mem
    obtain ⟨j,m,e⟩ := List.mem_map.mp mem
    exact h.1 (inj j i e ▸ m)

theorem map_inj {A B : Type} (f : A → B) (inj : ∀ a b, f a = f b → a=b)
    {xs ys : List A} (h : xs.map f = ys.map f) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at h
    | cons j ys =>
      simp only [List.map_cons,List.cons.injEq] at h ⊢
      exact ⟨inj _ _ h.1,ih h.2⟩

theorem digits_distinct (q k : Nat) : Distinct (digits q k) := by
  induction q generalizing k with
  | zero => exact True.intro
  | succ q ih =>
    rw [digits,Distinct]
    refine ⟨?_,map_distinct _ (fun _ _ e => skip_inj _ e) (ih _)⟩
    intro mem
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    unfold skipRank at e
    split at e <;> omega

theorem pieces {p q k : Nat} (pos : 0 < p) (bound : k < p*q) : k/p < q :=
  (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact bound)

theorem recover {p k l : Nat} (r : k%p=l%p) (d : k/p=l/p) : k=l := by
  have h := Nat.mod_add_div k p
  rw [r,d,Nat.mod_add_div] at h
  exact h.symm

theorem digits_inj (q : Nat) {k l : Nat} (a : k < fact q) (b : l < fact q)
    (e : digits q k = digits q l) : k=l := by
  induction q generalizing k l with
  | zero => simp only [fact] at a b; omega
  | succ q ih =>
    rw [digits,digits,List.cons.injEq] at e
    rw [fact] at a b
    have r := e.1
    have d := e.2
    rw [r] at d
    apply recover r
    exact ih (pieces (by omega) a) (pieces (by omega) b)
      (map_inj _ (fun _ _ g => skip_inj _ g) d)

def position (L : Int) (q i : Nat) : Int := L+q+1+2*(i:Int)
def code (L : Int) (q k : Nat) := (digits q k).map (position L q)

theorem code_length (L : Int) (q k : Nat) : (code L q k).length = q := by
  simp [code,digits_length]

theorem code_inj (L : Int) (q : Nat) {k l : Nat} (a : k < fact q) (b : l < fact q)
    (e : code L q k = code L q l) : k=l :=
  digits_inj q a b (map_inj (position L q) (by unfold position; intros; omega) e)

theorem encode {L u w : Int} {q : Nat} (xs : List Nat) (ok : Distinct xs)
    (bound : ∀ i, i ∈ xs → i<q) (lo : u+xs.length ≤ L+q)
    (hi : L+3*(q:Int) ≤ w-xs.length) : Order u w (xs.map (position L q)) := by
  induction xs generalizing u w with
  | nil => exact .nil _ _
  | cons i xs ih =>
    have h := bound i (by simp)
    simp only [List.length_cons] at lo hi
    rw [List.map_cons]
    refine .cons ?_ ?_ (ih ok.2 (fun j m => bound j (by simp [m])) (by omega) (by omega))
    · unfold position
      constructor <;> omega
    · intro v m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
      have ne : i≠j := fun e => ok.1 (e.symm ▸ mj)
      unfold position
      omega

theorem code_order (L : Int) (q k : Nat) : Order L (L+4*(q:Int)) (code L q k) :=
  encode _ (digits_distinct q k) (digits_lt q k) (by rw [digits_length]; omega) (by rw [digits_length]; omega)

#print axioms code_inj
end Belt

