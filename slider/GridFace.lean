-- SPDX-License-Identifier: MIT
import GridBarrier

/-!
把任意后缀固定在一个明确值，保留前缀自由。条目仍然是两张
完整棋盘的逐格二选一。补全方案之间的边按三个格子不同定义。
-/
namespace Grid
open Physical PuzzleLogic SwitchCost
variable {m n : Nat} {p : Panel (n+m)}

namespace Face

def entry (p : Panel (n+m)) (s : Bits m) (w : Bits n) := p.board (cat w s)

def mask (p : Panel (n+m)) (s : Bits m) : Offer :=
  ⟨p.side,p.blank,p.base,Offer.format (entry p s (zeros _)) (entry p s (ones _))
    (locations p.side)⟩

theorem left (p : Panel (n+m)) (s : Bits m) : (mask p s).left = entry p s (zeros _) := by
  funext x
  exact congrArg Prod.fst (Offer.lookup _ (entry p s (ones _)) _ x (in_locations x))

theorem right (p : Panel (n+m)) (s : Bits m) : (mask p s).right = entry p s (ones _) := by
  funext x
  exact congrArg Prod.snd (Offer.lookup (entry p s (zeros _)) _ _ x (in_locations x))

theorem fill (p : Panel (n+m)) (s : Bits m) : (mask p s).fill = candidates p.board s := by
  unfold Offer.fill
  rw [left,right]
  rfl

theorem cube (h : Complete p) (s : Bits m) : Cube (entry p s) (mask p s).fill := by
  rw [fill]
  exact p.gates.cube s (fun _ => closedPerm (h.reaches _))

theorem legal (h : Complete p) (s : Bits m) : (mask p s).Legal n := by
  refine ⟨p.corner,?_,Offer.position _ _ _,?_,(cube h s).countAll,?_,?_⟩
  · change p.base+2*n ≤ 2*(p.side*p.side)
    have := h.small.1
    omega
  · simp [mask,Offer.format]
  · rw [left,right]
    exact p.gates.size s
  intro A ok
  obtain ⟨w,rfl⟩ := (cube h s).onto A ok
  exact h.endpoints.2 _ (h.cube.ok (cat w s))

theorem locality (p : Panel (n+m)) (s : Bits m) (w u : Bits n) :
    Number (fun x => entry p s w x ≠ entry p s u x) (3*distance w u) := by
  have e := changed p.gates (cat w s) (cat u s)
  rw [distance_cat,ham_refl] at e
  exact e

theorem neighbor (p : Panel (n+m)) (s : Bits m) (w u : Bits n) :
    Nearby (entry p s w) (entry p s u) ↔ distance w u = 1 := by
  rw [entry,entry,Grid.adjacent_iff p.gates,distance_cat,ham_refl,Nat.add_zero]

#print axioms cube
#print axioms legal
#print axioms locality
#print axioms neighbor
end Face

namespace Offer

inductive Track (a : Offer) (limit : Nat) : Board a.n → Board a.n → Prop where
  | start {A : Board a.n} (valid : a.fill A) (small : Within a.rule A limit) : Track a limit A A
  | next {A B C : Board a.n} (old : Track a limit A B) (step : Nearby B C)
      (valid : a.fill C) (small : Within a.rule C limit) : Track a limit A C

variable {a : Offer} {L : Nat} {A B : Board a.n}

theorem Track.end_ok (path : Track a L A B) : a.fill B ∧ Within a.rule B L := by
  cases path <;> constructor <;> assumption

theorem Track.propagate (path : Track a L A B) (P : Board a.n → Prop) (init : P A)
    (step : ∀ U V, P U → Within a.rule U L → Nearby U V → a.fill V → Within a.rule V L → P V) :
    P B := by
  induction path with
  | start => exact init
  | next e near val small ih => exact step _ _ ih e.end_ok.2 near val small

def Barrier (a : Offer) (A : Board a.n) (peak : Nat) : Prop :=
  (∃ B, Track a peak A B ∧ Within a.rule B a.K) ∧
  ∀ limit B, Track a limit A B → Within a.rule B a.K → peak ≤ limit

#print axioms Track.propagate
end Offer

theorem Face.connect (p : Panel (n+m)) (s : Bits m) (limit : Nat)
    (all : ∀ w, Within p.rule (Face.entry p s w) limit) (h : Complete p)
    (w u : Bits n) :
    Offer.Track (Face.mask p s) limit (Face.entry p s w) (Face.entry p s u) := by
  generalize d : distance u w = k
  induction k generalizing u with
  | zero =>
    rw [ham_zero.mp d]
    exact .start ((Face.cube h _).ok _) (all _)
  | succ k ih =>
    have ne : u ≠ w := fun e => by rw [e,ham_refl] at d; contradiction
    obtain ⟨v,edge,near⟩ := Valley.edit ne
    rw [Valley.commute] at edge
    exact .next (ih v (by omega)) ((Face.neighbor p s _ _).mpr edge)
      ((Face.cube h _).ok _) (all _)

#print axioms Face.connect
end Grid
