-- SPDX-License-Identifier: MIT
-- 固定左部集合后，右部可任选一个自由顶点子集。
import MDFVectors
import MDFDigit
namespace MDFlow.Bip
open DirectedTRVB
variable {A B : Type}

def pop (xs : List A) (p : A → Bool) := (xs.filter p).length

theorem pop_cat (xs ys : List A) (p : A → Bool) :
    pop (xs++ys) p=pop xs p+pop ys p := by
  induction xs with
  | nil => simp [pop]
  | cons a xs ih =>
    unfold pop at *
    cases e : p a <;> simp [e,ih,List.filter_cons] <;> omega

theorem pop_map (xs : List A) (f : A → B) (p : B → Bool) :
    pop (xs.map f) p=pop xs (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold pop at *
    cases e : p (f a) <;> simp [e,ih,List.filter_cons]

theorem pop_const (xs : List A) (b : Bool) :
    pop xs (fun _ => b)=if b then xs.length else 0 := by
  induction xs with
  | nil => simp [pop]
  | cons x xs ih =>
    unfold pop at *
    cases b <;> simp [List.filter_cons] at * <;> exact ih

theorem pop_union (v : Enum A) (w : Enum B) (p : Sum A B → Bool) :
    pop (union v w).seq p =
      pop v.seq (fun x => p (.inl x))+pop w.seq (fun y => p (.inr y)) := by
  simp only [union,pop_cat,pop_map]

theorem pop_first (v : Enum A) (w : Enum B) (p : A → Bool) :
    pop (pairs v w).seq (fun x => p x.1) = w.seq.length*pop v.seq p := by
  change pop (gather (fun i => w.seq.map (Prod.mk i)) v.seq) _=_
  generalize v.seq=xs
  induction xs with
  | nil => simp [pop,gather]
  | cons x xs ih =>
    rw [gather,pop_cat,pop_map,ih]
    change pop w.seq (fun _ => p x) + _=_
    rw [pop_const]
    cases e : p x <;> simp [pop,List.filter_cons,e,Nat.mul_succ,Nat.add_comm]

theorem pop_zero (v : Enum A) (p : A → Bool) :
    pop v.seq p=0 ↔ ∀ x,p x=false := by
  simp [pop,List.length_eq_zero,List.filter_eq_nil,v.every]

variable {L R E : Type} (G : Graph L R E) [DecidableEq L] [DecidableEq R]
  (free : (L → Bool) → R → Bool)

def zone (s : L → Bool) := G.right.seq.filter (free s)
def fiber (s : L → Bool) := (bits (zone G free s)).map (Prod.mk s)

theorem fiber_clean (s : L → Bool) : Apart (fiber G free s) :=
  apart_image (bits_apart (apart_keep G.right.clean _)) (fun _ _ h => (Prod.mk.inj h).2)

theorem fiber_mem (s : Set L R) :
    s∈gather (fiber G free) (allBits G.left).seq ↔
    ∀ y,free s.1 y=false → s.2 y=false := by
  rw [mem_gather]
  constructor
  · rintro ⟨v,_,a⟩
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
    intro y h
    change free v y=false at h
    exact off m y (by simp [zone,List.mem_filter,h])
  · intro h
    refine ⟨s.1,(allBits G.left).every _,List.mem_map.mpr ⟨s.2,on_bits ?_,rfl⟩⟩
    intro y m
    exact h y (by simpa [zone,List.mem_filter,G.right.every] using m)

theorem fiber_len (xs : List (L → Bool)) :
    (gather (fiber G free) xs).length=powers 2 (fun s => pop G.right.seq (free s)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gather,List.length_append,ih,powers,fiber,List.length_map,bits_len]
    rfl

theorem count_by_fiber (h : ∀ s,IsSet G s ↔ ∀ y,free s.1 y=false → s.2 y=false) :
    number G=powers 2 (fun s => pop G.right.seq (free s)) (allBits G.left).seq := by
  apply (independent_card G).unique
  refine ⟨gather (fiber G free) (allBits G.left).seq,?_,?_,fiber_len G free _⟩
  · apply apart_gather (allBits G.left).clean (fun p => some p.1) (fiber_clean G free)
    intro x p m
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
    rfl
  exact fun s => (fiber_mem G free s).trans (h s).symm

#print axioms count_by_fiber
end MDFlow.Bip
