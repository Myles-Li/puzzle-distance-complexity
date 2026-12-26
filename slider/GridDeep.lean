-- SPDX-License-Identifier: MIT
import GridFace

/-!
把截断代价放到固定尺寸的标准滑块。任一错误中心的费用为 K+2。
在每一步改变三个格子的补全链上，到唯一全局最优的最低可能峰值
恰为 K+4m，故峰值相对该中心高出 4m−2 步。
-/
namespace Grid.Dense
open Physical PuzzleLogic SwitchCost
variable {m : Nat} {p : Panel (width m)}

def suffix (t : Bits m) := cat t (zeros (radius m))
def select (p : Panel (width m)) (t : Bits m) (w : Point m) :=
  Face.entry p (suffix t) w
def mask (p : Panel (width m)) (t : Bits m) := Face.mask p (suffix t)
def answer (K : Nat) (t : Bits m) (w : Point m) := K+2*value t w

structure Ready (p : Panel (width m)) : Prop where
  pos : 0 < m
  physical : Complete p
  valid : p.Valid (Holds (script m))

namespace Ready

theorem cube (h : Ready p) (t : Bits m) : Cube (select p t) (mask p t).fill :=
  Face.cube h.physical _

theorem exact_answer (h : Ready p) (t : Bits m) (w : Point m) :
    Exact p.rule (select p t w) (answer p.base t w) := by
  have a := charge h.pos t w
  obtain ⟨q,x,yes,_⟩ := a.1
  exact ((h.physical.standard h.valid).exact ⟨q,x,yes⟩ (key t w) _).mpr a

theorem zero (h : Ready p) (t : Bits m) :
    Exact p.rule (select p t (code t)) p.base := by
  have e := h.exact_answer t (code t)
  rw [answer,(global_min h.pos _ _).mpr rfl,Nat.mul_zero,Nat.add_zero] at e
  exact e

theorem only (h : Ready p) (t : Bits m) (A : Board p.side) (good : (mask p t).fill A) :
    Within p.rule A p.base ↔ A = select p t (code t) := by
  obtain ⟨w,rfl⟩ := (h.cube t).onto A good
  constructor
  · intro cheap
    have cost := (h.exact_answer t w).threshold.mp cheap
    unfold answer at cost
    exact congrArg (select p t) ((global_min h.pos _ _).mp (by omega))
  intro eq
  rw [eq]
  exact (h.zero t).1

theorem plateau (h : Ready p) (t : Bits m) (w : Point m) :
    Within p.rule (select p t w) (p.base+4*m) := by
  rw [(h.exact_answer t w).threshold,answer]
  have e := cap t w
  unfold radius at e
  omega

theorem iff_trap (h : Ready p) (t : Bits m) (w : Point m) :
    Valley.FalseMinimum (mask p t) (select p t w) ↔ Trap t w := by
  have here := h.exact_answer t w
  constructor
  · rintro ⟨k,over,atK,strict⟩
    have eq := here.unique atK
    change p.base < k at over
    unfold answer at eq
    refine ⟨by omega,?_⟩
    intro u step
    have no := strict (select p t u) ((h.cube t).ok u)
      ((Face.neighbor _ _ _ _).mpr step)
    have cmp : ¬answer p.base t u ≤ k := fun le => no ((h.exact_answer t u).threshold.mpr le)
    unfold answer at cmp
    omega
  rintro ⟨nonzero,pit⟩
  refine ⟨_,?_,here,?_⟩
  · change p.base < answer p.base t w
    unfold answer
    omega
  intro B ok edge small
  obtain ⟨u,rfl⟩ := (h.cube t).onto B ok
  have less := pit u ((Face.neighbor _ _ _ _).mp edge)
  have cmp := (h.exact_answer t u).threshold.mp small
  unfold answer at cmp
  omega

theorem count (h : Ready p) (t : Bits m) :
    Number (fun A => (mask p t).fill A ∧ Valley.FalseMinimum (mask p t) A) (2^m-1) :=
  ((h.cube t).parsimonious (h.iff_trap t) _).mpr (traps h.pos t)

#print axioms exact_answer
#print axioms only
#print axioms count
end Ready

namespace Ready

theorem track_decode (h : Ready p) {t : Bits m} {w u : Point m} {L : Nat}
    (cheap : L < p.base+4*m)
    (path : Offer.Track (mask p t) L (select p t w) (select p t u)) : decode w = decode u := by
  let C := fun A : Board p.side => ∃ v, A = select p t v ∧ decode w = decode v
  have low (v : Point m) (within : Within (mask p t).rule (select p t v) L) :
      value t v < radius m := by
    have a := (h.exact_answer t v).threshold.mp within
    unfold answer at a
    unfold radius
    omega
  have step (A B : Board p.side) (a : C A) (first : Within (mask p t).rule A L)
      (edge : Nearby A B) (good : (mask p t).fill B) (next : Within (mask p t).rule B L) :
      C B := by
    obtain ⟨v,rfl,eq⟩ := a
    obtain ⟨r,rfl⟩ := (h.cube t).onto B good
    have near := (Face.neighbor p (suffix t) v r).mp edge
    exact ⟨r,rfl,eq.trans (stay (low v first) (low r next) near)⟩
  obtain ⟨v,eq,d⟩ := path.propagate C ⟨w,rfl,rfl⟩ step
  rw [(h.cube t).one _ _ eq]
  exact d

theorem barrier (h : Ready p) {x t : Bits m} (ne : x ≠ t) :
    Offer.Barrier (mask p t) (select p t (code x)) (p.base+4*m) := by
  constructor
  · refine ⟨select p t (code t),?_,(h.zero t).1⟩
    exact Face.connect _ _ _ (h.plateau t) h.physical _ _
  intro L A path goal
  rw [(h.only t A path.end_ok.1).mp goal] at path
  apply Nat.le_of_not_lt
  intro small
  have eq := h.track_decode small path
  rw [origin _ h.pos,origin _ h.pos] at eq
  exact ne eq

def Wall (a : Offer) (m : Nat) (A : Board a.n) :=
  Exact a.rule A (a.K+2) ∧ a.Barrier A (a.K+4*m) ∧
  ∀ B, a.fill B → ∀ d, 1 ≤ d → d ≤ radius m →
    Number (fun i => A i ≠ B i) (3*d) →
    Exact a.rule B (a.K+2*(min (radius m) (d+1)))

theorem wall (h : Ready p) (t : Bits m) (A : Board p.side)
    (ok : (mask p t).fill A) (trap : Valley.FalseMinimum (mask p t) A) :
    Wall (mask p t) m A := by
  obtain ⟨w,rfl⟩ := (h.cube t).onto A ok
  obtain ⟨x,ne,rfl⟩ := (trap_iff h.pos t w).mp ((h.iff_trap t w).mp trap)
  obtain ⟨init,cost⟩ := shell h.pos ne
  refine ⟨?_,h.barrier ne,?_⟩
  · have e := h.exact_answer t (code x)
    rw [answer,init] at e
    exact e
  intro B good d pos short size
  obtain ⟨u,rfl⟩ := (h.cube t).onto B good
  have eq := size.unique (Face.locality p (suffix t) (code x) u)
  have same : d = distance (code x) u := by omega
  subst d
  have e := h.exact_answer t u
  rw [answer,(cost u pos short).1] at e
  exact e

#print axioms track_decode
#print axioms barrier
#print axioms wall
end Ready

end Grid.Dense
