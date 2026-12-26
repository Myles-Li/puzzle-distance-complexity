-- SPDX-License-Identifier: MIT
import GridSecret

/-!
在题面上按两个完整盘值不同的格子个数度量邻近性。
可见位串的汉明距离一恰好就是三个格子改变。
-/
namespace Grid
open PuzzleLogic SwitchCost Physical
variable {V U : Type} {m n : Nat}

namespace Valley

def hits (f : V → Bool) : List V → Nat
  | [] => 0
  | x::xs => (f x).toNat + hits f xs

theorem hits_map (f : V → Bool) (g : U → V) (xs : List U) :
    hits f (xs.map g) = hits (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,hits,ih]

theorem hits_filter (f : V → Bool) (xs : List V) : (xs.filter f).length = hits f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases eq : f x <;> simp [List.filter_cons,eq,hits,ih,Nat.add_comm]

theorem hits_indices (f : Fin m → Bool) : hits f (indices m) = count f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [indices,hits,hits_map,ih]
    rfl

theorem hits_triples (f : Fin m → Bool) (xs : List (Fin m)) :
    hits (fun a : Fin m × Option Bool => f a.1)
      (xs.bind (fun i => [(i,none),(i,some false),(i,some true)])) = 3*hits f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x).toNat + ((f x).toNat + ((f x).toNat +
      hits (fun a : Fin m × Option Bool => f a.1)
        (xs.bind (fun i => [(i,none),(i,some false),(i,some true)])))) = _
    rw [ih,hits]
    omega

theorem hits_slots (f : Fin m → Bool) :
    ((Slots m).filter (fun a => f a.1)).length = 3*count f := by
  rw [hits_filter,Slots,hits_triples,hits_indices]

#print axioms hits_slots
end Valley

theorem changed {d : Bits m → V → V} (g : Gates d) (x y : Bits m) :
    Number (fun v => d x v ≠ d y v) (3*distance x y) := by
  let key := fun z : Fin m × Option Bool => g.slot z.1 z.2
  let test := fun z : Fin m × Option Bool => miss x y z.1
  let xs := (Slots m).filter test
  have once : Simple xs := (slots_list m).1.keep _
  refine ⟨xs.map key,⟨once.map key ?_,?_⟩,?_⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ eq
    obtain ⟨rfl,rfl⟩ := g.slot_one i j u v eq
    rfl
  · intro v
    dsimp only
    rw [List.mem_map,g.moved]
    constructor
    · rintro ⟨⟨i,u⟩,mem,rfl⟩
      have diff := (List.mem_filter.mp mem).2
      exact ⟨i,u,rfl,by simpa [test,miss] using diff⟩
    rintro ⟨i,u,eq,diff⟩
    exact ⟨(i,u),List.mem_filter.mpr ⟨((slots_list m).2 _).mpr trivial,
      by simp [test,miss,diff]⟩,eq.symm⟩
  rw [List.length_map]
  exact Valley.hits_slots (miss x y)

def Nearby (A B : Board n) := Number (fun x => A x ≠ B x) 3

theorem adjacent_iff {d : Bits m → Board n} (g : Gates d) (x y : Bits m) :
    Nearby (d x) (d y) ↔ distance x y = 1 := by
  have h := changed g x y
  constructor
  · intro ok
    have := h.unique ok
    omega
  intro eq
  rw [eq] at h
  exact h

#print axioms changed
#print axioms adjacent_iff
end Grid
