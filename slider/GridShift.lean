-- SPDX-License-Identifier: MIT
import GridRandom

/-!
匹配随机下界。固定 k+1 个不同的重复码，把它们按同一枚均匀随机串
异或平移。前 k 个码逐一核验，最后一个码用作未命中时的猜测。
-/
namespace Grid.Valley
open PuzzleLogic SwitchCost
variable {m k : Nat}

theorem cancel (r t : Bits m) : vx r (vx r t) = t := by
  funext i
  simp only [vx,bx]
  cases r i <;> cases t i <;> rfl

theorem interchange (r t : Bits m) : vx r t = vx t r := by
  funext i
  simp only [vx,bx]
  cases r i <;> cases t i <;> rfl

theorem vx_one (r x y : Bits m) (eq : vx r x = vx r y) : x=y := by
  have h := congrArg (vx r) eq
  rwa [cancel,cancel] at h

theorem shifted (r x t : Bits m) : vx r x = t ↔ vx t r = x := by
  rw [interchange t r]
  constructor
  · rintro rfl
    exact cancel _ _
  intro eq
  rw [←eq,cancel]

theorem prefix_list {V : Type} (xs : List V) (ok : Simple xs) (d : Nat) (le : d ≤ xs.length) :
    ∃ ys : List V, ys.length = d ∧ Simple ys ∧ ∀ x, x ∈ ys → x ∈ xs := by
  induction d generalizing xs with
  | zero => exact ⟨[],rfl,True.intro,fun _ h => by contradiction⟩
  | succ d ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨ys,len,once,sub⟩ := ih xs ok.2 (Nat.le_of_succ_le_succ le)
      refine ⟨x::ys,by rw [List.length_cons,len],⟨fun mem => ok.1 (sub _ mem),once⟩,?_⟩
      intro i mem
      exact List.mem_cons.mpr ((List.mem_cons.mp mem).imp_right (sub i))

namespace Strategy

def translated (K : Nat) (a r : Bits m) :
    (xs : List (Bits m)) → Strategy m xs.length
  | [] => .done (copies (vx r a))
  | x::xs => .ask (copies (vx r x)) (fun s =>
      if s=K then .done (copies (vx r x)) else translated K a r xs)

theorem translated_ok (K : Nat) (a r t : Bits m) (xs : List (Bits m)) :
    (translated K a r xs).wins K t = true ↔ vx t r ∈ a::xs := by
  rw [solves]
  induction xs with
  | nil =>
    simp only [translated,run,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨fun h => (shifted _ _ _).mp (copies_one _ _ h),
      fun h => congrArg copies ((shifted _ _ _).mpr h)⟩
  | cons x xs ih =>
    rw [translated,run]
    by_cases hit : answer K t (copies (vx r x)) = K
    · have eq := (zero_cost _ _ _).mp hit
      have yes := (shifted _ _ _).mp (copies_one _ _ eq)
      rw [if_pos hit,run]
      exact iff_of_true eq (by simp [yes])
    have ne : vx t r ≠ x := fun e => hit ((zero_cost _ _ _).mpr
      (congrArg copies ((shifted _ _ _).mpr e)))
    rw [if_neg hit,ih]
    simp [ne]

def rotations (K : Nat) (a : Bits m) (xs : List (Bits m)) :=
  (words m).map (fun r => translated K a r xs)

theorem success (K : Nat) (a : Bits m) (xs : List (Bits m))
    (good : Simple (a::xs)) (t : Bits m) :
    countWins K (rotations K a xs) t = xs.length+1 := by
  unfold countWins rotations
  rw [hits_map,←hits_filter]
  let keep := fun r => (translated K a r xs).wins K t
  let found := (words m).filter keep
  let shifts := (a::xs).map (vx t)
  have ok : ∀ r, r ∈ found ↔ r ∈ shifts := by
    intro r
    rw [List.mem_filter,List.mem_map]
    constructor
    · rintro ⟨_,yes⟩
      exact ⟨_,(translated_ok K a r t xs).mp yes,cancel t r⟩
    rintro ⟨x,mem,rfl⟩
    exact ⟨((words_list _).2 _).mpr trivial,
      (translated_ok _ _ _ _ _).mpr (by rw [cancel];exact mem)⟩
  have eq : found.length = shifts.length :=
    Nat.le_antisymm (((words_list m).1.keep keep).shorter (fun r => (ok r).mp))
      ((good.map _ (vx_one t)).shorter (fun r => (ok r).mpr))
  exact eq.trans (List.length_map _ _)

#print axioms prefix_list
#print axioms translated_ok
#print axioms success
end Strategy

namespace Strategy

theorem random_sharp (m k K : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Strategy m k), ds.length = 2^m ∧ ∀ t, countWins K ds t = k+1 := by
  rw [← words_size] at room
  obtain ⟨ys,len,good,_⟩ := prefix_list _ (words_list m).1 _ room
  cases ys with
  | nil => contradiction
  | cons a xs =>
    have eq := Nat.succ.inj len
    subst k
    refine ⟨rotations K a xs,?_,success K a xs good⟩
    rw [rotations,List.length_map,words_size]

#print axioms random_sharp
end Strategy

end Grid.Valley
