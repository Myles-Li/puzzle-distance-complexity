/-
SPDX-License-Identifier: MIT
用整数尺度 L，把真实剩余距离减去 c/L 步再截断到零。
当 0<c<2L 时，最优解长以内只涉及起点、倒数一步、目标三个阈值。
-/
import TraceCut
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {c T j : Nat}

noncomputable def discount (E : X → X → Prop) (t : X) (L c : Nat) (x : X) :=
  L * Relative.distance E t x - c

theorem price (opt : Exact E x t b) (L c : Nat) :
    discount E t L c x=L*b-c := by unfold discount;rw [distance_value opt]

theorem cheap (E : X → X → Prop) (t : X) (positive : 0<L) (cut : 0<c) :
    Geo.Below E t (discount E t L c) L := by
  have home : Exact E t t 0 := ⟨.root,fun _ _ => Nat.zero_le _⟩
  refine ⟨by simp [price home],?_⟩
  intro x b opt large
  rw [price opt]
  have := Nat.mul_pos positive large
  omega

theorem discount_close (E : X → X → Prop) (s t : X) (small : c<L*r) :
    Close E s t (discount E t L c) L r := by
  intro x a b _ opt
  rw [price opt]
  omega

theorem discount_consistent (rev : ∀ ⦃x y⦄, E x y → E y x)
    (t : X) (L c : Nat) (e : E x y) :
    discount E t L c x≤discount E t L c y+L := by
  have cmp := Relative.top_consistent rev t 1 0 e
  simp only [Relative.top,Nat.sub_zero,Nat.one_mul] at cmp
  change Relative.distance E t x≤Relative.distance E t y+1 at cmp
  have := Nat.mul_le_mul_left L cmp
  rw [Nat.mul_succ] at this
  unfold discount
  omega

theorem above_start (opt : Exact E s t D) (ret : Returns E s t)
    (skip : Gap E s t D 2) (small : c<L*2)
    (gen : Generated E s (discount E t L c) L j) (up : L*D-c<j) (cap : j≤L*D) :
    j=L*D ∨ j=L*D-L := by
  obtain ⟨v,p,eq⟩ := gen
  have first := p.good.1
  obtain ⟨b,q,total⟩ := fitted ret skip (discount_close E s t small) first
    (Nat.le_trans (Nat.le_of_eq eq) cap)
  have suffixOpt := suffix opt.2 first q total
  rw [key,price suffixOpt] at eq
  have sum : L*v.g + L*b=L*D := by rw [←Nat.mul_add,total]
  have short : b≤1 := by
    by_cases high : 2≤b
    · have := Nat.mul_le_mul_left L high
      omega
    omega
  rcases Nat.eq_zero_or_pos b with zero|pos
  · left
    rw [zero,Nat.mul_zero] at sum eq
    omega
  right
  rw [show b=1 by omega,Nat.mul_one] at sum eq
  omega

variable [DecidableEq X]

theorem fail_under (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D 2)
    (cut : 0<c) (small : c<L*2)
    (minT : L*D-c≤T) (notYet : T<L*D) (prune : Bool) :
    ∃ j log, IDAStar.trial next (discount E t L c) L s t prune T=.failed (some j) log ∧
      T<j ∧ (j=L*D ∨ j=L*D-L) := by
  have low := cheap E t pos cut
  cases e : IDAStar.trial next (discount E t L c) L s t prune T with
  | solved v xs =>
    have spec := trial_spec enum pos (discount E t L c) s t prune T
    rw [e] at spec
    obtain ⟨_,p,key⟩ := spec
    have := Nat.mul_le_mul_left L (opt.2 _ p)
    omega
  | failed lim log =>
    obtain ⟨j,h,up,bound⟩ := advances enum low.admissible pos opt.1 e
    rw [h] at e
    exact ⟨j,log,by rw [h],up,above_start opt ret skip small (returned enum e) (by omega) bound⟩

theorem cannot_skip (enum : Enumerates E next) (opt : Exact E s t D) (pos : 0<L)
    (large : L<c) (bad : IDAStar.trial next (discount E t L c) L s t prune T=
      .failed (some (L*D)) log) : L*D-L≤T := by
  have ok := trial_spec enum pos (discount E t L c) s t prune T
  rw [bad] at ok
  change Failure next (discount E t L c) L T t prune [root s] (some (L*D)) log at ok
  have low := (cheap E t pos (show 0<c by omega)).route opt
  have w := opt.1
  cases w with
  | root => simp
  | @snoc k x _ path e =>
    have tail := Walk.snoc Walk.root e
    have p := low.path path tail rfl (by decide)
    obtain ⟨v,hv,same,_⟩ := failed_expands enum pos bad
      (fun _ u => Nat.le_of_eq (Option.some.inj u)) p
    have good : GoodLog (Linked E s) (IDAStar.trial next (discount E t L c) L s t prune T) :=
      link_log enum .start _ _ _ _ _ _
    rw [bad] at good
    have z := (good _ hv).good.1
    rw [same] at z
    have bound := opt.2 _ (.snoc z e)
    have keyv := (ok.normal v hv).2
    have := Nat.mul_le_mul_left L (show k≤v.g by omega)
    rw [Nat.mul_succ]
    unfold key at keyv
    omega

#print axioms fail_under
#print axioms cannot_skip
end Geo.Near

