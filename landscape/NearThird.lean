/-
SPDX-License-Identifier: MIT
真实余距减去严格介于一和两步的常数再截断时，第一轮恰好展开剩余至少两步的最短解前缀。
第二轮失败的全前缀和第三轮单条最短解分别由既有定理处理。
-/
import NearPrice
open OptimalSearch OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {D L a b k r : Nat}
open OptimalSearch.IDAStar
variable {prune : Bool} {u v : Frame X} {log : List (Frame X)} {c T : Nat}

def TwoLeft (E : X → X → Prop) (s t : X) (D : Nat) (u : Frame X) :=
  Linked E s u ∧ ∃ b, Walk E u.x b t ∧ u.g+b=D ∧ 2≤b

theorem early_price (opt : Exact E s t D)
    (large : L<c) (small : c<L*2) (p : Walk E s a x)
    (q : Walk E x b t) (eq : a+b=D) (long : 2≤b) :
    L*a+discount E t L c x<L*D-L := by
  have degree := Nat.mul_le_mul_left L long
  rw [price (suffix opt.2 p q eq),←eq,Nat.mul_add]
  omega

theorem early_simple (opt : Exact E s t D)
    (large : L<c) (small : c<L*2) (p : TwoLeft E s t D u) :
    Simple E (discount E t L c) L (L*D-L) s u := by
  obtain ⟨q,b,w,eq,long⟩ := p
  induction q generalizing b with
  | start =>
    have h := early_price opt large small Walk.root w eq long
    exact .start (by simpa using h)
  | @step v y prior e ih =>
    have frontier := prior.good
    have first := frontier.1
    change Walk E y b t at w
    change v.g+1+b=D at eq
    have pre := ih (b+1) (Walk.cons e w) (by omega) (by omega)
    refine .step pre e ?_ (early_price opt large small (.snoc first e) w eq long)
    intro m
    rcases List.mem_cons.mp m with rfl|m
    · have := opt.2 _ (first.join w)
      omega
    obtain ⟨k,earlier,toward⟩ := frontier.2 _ m
    have := opt.2 _ (toward.join w)
    omega

variable [DecidableEq X]

theorem early_log (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D 2)
    (large : L<c) (small : c<L*2)
    (failed : IDAStar.trial next (discount E t L c) L s t prune T=
      .failed (some (L*D-L)) log)
    (v : Frame X) : v∈log ↔ TwoLeft E s t D v := by
  have ok := trial_spec enum pos (discount E t L c) s t prune T
  rw [failed] at ok
  change Failure next (discount E t L c) L T t prune [root s] (some (L*D-L)) log at ok
  have links : GoodLog (Linked E s) (IDAStar.trial next (discount E t L c) L s t prune T) :=
    link_log enum .start _ _ _ _ _ _
  rw [failed] at links
  constructor
  · intro m
    have fee := (ok.normal v m).2
    have p := links v m
    have j := ok.greater _ rfl
    unfold key at fee
    obtain ⟨b,q,eq⟩ := fitted ret skip (discount_close E s t small) p.good.1 (by omega)
    refine ⟨p,b,q,eq,?_⟩
    have bound : v.g+1<D := by
      by_cases wrong : D≤v.g+1
      · have := Nat.mul_le_mul_left L wrong
        rw [Nat.mul_succ] at this
        omega
      omega
    omega
  intro p
  exact failure_has ok enum (fun _ e => Nat.le_of_eq (Option.some.inj e))
    (early_simple opt large small p)

theorem skip_round (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<L) (skip : Gap E s t D 2)
    (large : L<c) (small : c<L*2) (long : 2≤D) (prune : Bool) :
    ∃ log, IDAStar.trial next (discount E t L c) L s t prune (L*D-c)=
      .failed (some (L*D-L)) log := by
  have top := Nat.mul_le_mul_left L long
  obtain ⟨j,l,bad,_,a|b⟩ := fail_under enum ret opt pos skip
    (show 0<c by omega) small (Nat.le_refl _) (by omega) prune
  · rw [a] at bad
    have := cannot_skip enum opt pos large bad
    omega
  exact ⟨l,by rw [←b];exact bad⟩

#print axioms early_log
#print axioms skip_round
end Geo.Near

