-- SPDX-License-Identifier: MIT
import GridEnvelope

/-!
所有阈值的连通分量精确分类。两端都未超额且尚未到达峰值时，
恰好在同一解码中心的两盘连通。达到峰值后整个补全立方体连通。
-/
namespace Grid
open Physical PuzzleLogic SwitchCost
variable {m n : Nat}

theorem Nearby.flip {A B : Board n} (edge : Nearby A B) : Nearby B A := by
  have same : (fun i => B i ≠ A i) = (fun i => A i ≠ B i) :=
    funext (fun _ => propext ⟨Ne.symm,Ne.symm⟩)
  rw [Nearby,same]
  exact edge

namespace Offer.Track
variable {a : Offer} {L : Nat} {A B C : Board a.n}

theorem first_ok (path : Track a L A B) : a.fill A ∧ Within a.rule A L := by
  induction path with
  | start ok small => exact ⟨ok,small⟩
  | next _ _ _ _ ih => exact ih

theorem cat (left : Track a L A B) (right : Track a L B C) : Track a L A C := by
  induction right with
  | start => exact left
  | next _ step ok small ih => exact .next ih step ok small

theorem back (path : Track a L A B) : Track a L B A := by
  induction path with
  | start ok small => exact .start ok small
  | next e step ok small ih =>
    exact cat (.next (.start ok small) step.flip e.end_ok.1 e.end_ok.2) ih

#print axioms back
end Offer.Track

namespace Dense.Ready
variable {p : Panel (width m)} {L : Nat}

theorem climb (h : Ready p) (t x : Bits m) (w : Point m)
    (good : p.base + 2*(distance w (code x) + Valley.penalty t x) ≤ L) :
    Offer.Track (mask p t) L (select p t (code x)) (select p t w) := by
  have fit (v : Point m) (budget : p.base + 2*(distance v (code x) + Valley.penalty t x) ≤ L) :
      Within p.rule (select p t v) L := by
    rw [(h.exact_answer t v).threshold,answer]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (via t x v)) _) budget
  generalize eq : distance w (code x) = d at good
  induction d generalizing w with
  | zero =>
    have e := ham_zero.mp eq
    rw [e]
    exact .start ((h.cube t).ok _) (fit _ (by rw [ham_refl];exact good))
  | succ d ih =>
    have ne : w ≠ code x := fun e => by rw [e,ham_refl] at eq;contradiction
    obtain ⟨v,step,dist⟩ := Valley.edit ne
    rw [Valley.commute] at step
    exact .next (ih v (by omega) (by omega)) ((Face.neighbor _ _ _ _).mpr step)
      ((h.cube t).ok w) (fit _ (by omega))

theorem components (h : Ready p) (t : Bits m) (w u : Point m) (L : Nat) :
    Offer.Track (mask p t) L (select p t w) (select p t u) ↔
      Within p.rule (select p t w) L ∧ Within p.rule (select p t u) L ∧
        (p.base+4*m ≤ L ∨ decode w = decode u) := by
  constructor
  · intro path
    refine ⟨path.first_ok.2,path.end_ok.2,?_⟩
    by_cases high : p.base+4*m ≤ L
    · exact .inl high
    exact .inr (h.track_decode (Nat.lt_of_not_le high) path)
  rintro ⟨a,b,branch⟩
  by_cases high : p.base+4*m ≤ L
  · exact Face.connect p (suffix t) L (fun v => (h.plateau t v).mono high) h.physical w u
  have via_center (v : Point m) (small : Within p.rule (select p t v) L) :
      Offer.Track (mask p t) L (select p t (code (decode v))) (select p t v) := by
    apply h.climb
    have e := (h.exact_answer t v).threshold.mp small
    unfold answer value radius at e
    omega
  have start := (via_center w a).back
  rw [branch.resolve_left high] at start
  exact start.cat (via_center u b)

#print axioms climb
#print axioms components
end Dense.Ready

def Offer.Components (a : Offer) (L k : Nat) :=
  ∃ H : Board a.n → Prop, Number H k ∧
    (∀ A, H A → a.fill A ∧ Within a.rule A L) ∧
    (∀ A B, H A → H B → a.Track L A B → A=B) ∧
    (∀ A, a.fill A → Within a.rule A L → ∃ B, H B ∧ a.Track L A B)

theorem Dense.Ready.range_count {p : Panel (Dense.width m)} (h : Dense.Ready p) (t : Bits m)
    {L : Nat} (opens : p.base+2 ≤ L) (sealed : L < p.base+4*m) :
    (Dense.mask p t).Components L (2^m) := by
  let center := fun x => Dense.select p t (Dense.code x)
  let H := fun A => ∃ x, center x=A
  have cube : Cube center H :=
    ⟨fun x y eq => Dense.injective x y ((h.cube t).one _ _ eq),fun x => ⟨x,rfl⟩,fun _ ok => ok⟩
  have fit (x : Bits m) : Within p.rule (center x) L := by
    rw [(h.exact_answer t _).threshold,Dense.answer]
    have b := Dense.via t x (Dense.code x)
    rw [ham_refl] at b
    unfold Valley.penalty at b
    split at b <;> omega
  refine ⟨H,cube.countAll,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(h.cube t).ok _,fit _⟩
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ path
    have eq := h.track_decode sealed path
    rw [Dense.origin _ h.pos,Dense.origin _ h.pos] at eq
    exact congrArg center eq
  intro A good cheap
  obtain ⟨w,rfl⟩ := (h.cube t).onto A good
  exact ⟨center (Dense.decode w),⟨_,rfl⟩,(h.components _ _ _ _).mpr
    ⟨cheap,fit _,.inr (Dense.origin _ h.pos).symm⟩⟩

#print axioms Dense.Ready.range_count

end Grid
