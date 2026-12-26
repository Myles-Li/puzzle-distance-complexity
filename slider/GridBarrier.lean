-- SPDX-License-Identifier: MIT
import GridDecoder

/-!
归一化费用小于截断值时，任意一步汉明邻接都不能换盆。
每个错误中心的全部 1 至 R 距离邻点都更贵。
-/
namespace Grid.Dense
open PuzzleLogic SwitchCost
variable {m : Nat}

theorem zero_dist (x : Bits m) : distance (code x) (code x) = 0 := ham_refl _

theorem closed_value (t x : Bits m) (w : Point m) (near : distance w (code x) ≤ radius m) :
    value t w = min (radius m) (distance w (code x) + Valley.penalty t x) := by
  by_cases same : decode w = x
  · rw [value,same]
  have far : radius m < distance w (code (decode w)) :=
    Nat.lt_of_not_le (fun bad => same (distinct _ _ _ bad near))
  have edge : radius m ≤ distance w (code x) :=
    Nat.le_of_not_lt (fun low => same (decode_ok low))
  unfold value
  omega

theorem shell (pos : 0<m) {t x : Bits m} (ne : x ≠ t) :
    value t (code x) = 1 ∧ ∀ w, 0 < distance (code x) w →
    distance (code x) w ≤ radius m →
      value t w = min (radius m) (distance (code x) w + 1) ∧ 1 < value t w := by
  have large := large pos
  constructor
  · rw [local_value _ x _ (by rw [ham_refl];omega),ham_refl,Valley.paid ne]
  intro w step bound
  rw [Valley.commute] at step bound ⊢
  rw [closed_value _ _ _ bound,Valley.paid ne]
  exact ⟨rfl,by omega⟩

theorem stay {w u : Point m} {t : Bits m} (first : value t w < radius m)
    (next : value t u < radius m) (step : distance w u = 1) : decode w = decode u := by
  have a : distance w (code (decode w)) < radius m := by unfold value at first;omega
  have b : distance u (code (decode u)) < radius m := by unfold value at next;omega
  have near := Valley.triangle w u (code (decode u))
  exact distinct _ _ w (Nat.le_of_lt a) (by omega)

theorem has_neighbor (pos : 0<m) (w : Point m) : ∃ u, distance w u = 1 := by
  have atLeast : 0 < length m := by unfold length;omega
  let i : Fin (length m) := ⟨0,atLeast⟩
  have ne : w ≠ fun j => !(w j) := by
    intro bad
    have h : w i = !(w i) := congrFun bad i
    cases e : w i <;> rw [e] at h <;> contradiction
  obtain ⟨u,step,_⟩ := Valley.edit ne
  exact ⟨u,step⟩

theorem descend (pos : 0<m) (t : Bits m) (w : Point m) (outside : w ≠ code (decode w)) :
    ∃ u, distance w u = 1 ∧ value t u ≤ value t w := by
  by_cases top : value t w = radius m
  · obtain ⟨u,step⟩ := has_neighbor pos w
    exact ⟨u,step,top.symm ▸ cap t u⟩
  obtain ⟨u,step,eq⟩ := Valley.edit outside
  have near : distance w (code (decode w)) < radius m := by unfold value at top; omega
  have cost := local_value t _ _ near
  have small := via t (decode w) u
  exact ⟨u,step,by omega⟩

def Trap (t : Bits m) (w : Point m) :=
  value t w ≠ 0 ∧ ∀ u, distance w u = 1 → value t w < value t u

theorem trap_iff (pos : 0<m) (t : Bits m) (w : Point m) :
    Trap t w ↔ ∃ x, x ≠ t ∧ code x=w := by
  constructor
  · rintro ⟨falseMin,localMin⟩
    have center : w = code (decode w) := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨u,step,down⟩ := descend pos t w bad
      exact Nat.not_lt.mpr down (localMin _ step)
    exact ⟨decode w,fun e => falseMin ((global_min pos t w).mpr (center.trans
      (congrArg code e))),center.symm⟩
  rintro ⟨x,diff,rfl⟩
  obtain ⟨one,ring⟩ := shell pos diff
  refine ⟨by omega,?_⟩
  intro u step
  have bd := large pos
  rw [one]
  exact (ring u (by omega) (by omega)).2

theorem traps (pos : 0<m) (t : Bits m) : Number (Trap t) (2^m-1) := by
  obtain ⟨xs,⟨simple,all⟩,len⟩ := Valley.outside t
  refine ⟨xs.map code,⟨simple.map _ injective,?_⟩,by rw [List.length_map,len]⟩
  intro w
  rw [List.mem_map,trap_iff pos]
  simp only [all]

#print axioms shell
#print axioms stay
#print axioms traps
end Grid.Dense
