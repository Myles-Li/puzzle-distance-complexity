-- SPDX-License-Identifier: MIT
-- 共用置换编码的相同步只搬运差异清单。每个改动的下标至多再影响三个位置。
import SteerRule
import AvgDistance
import sparse.ExactLocal
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

variable {n r i j z : Nat} {A B X : Board} {f : Board → Nat} {L : List Cell}

theorem same_swap (cover : diff L A B) (u v : Cell) :
    diff (L.map (exchange u v)) (swap u v A) (swap u v B) := by
  intro p ne
  exact List.mem_map.mpr ⟨exchange u v p,cover _ ne,exchange_twice _ _ _⟩

theorem two_swaps (cover : diff L A B) (u v w : Cell) :
    diff (u::v::w::L) (swap u v A) (swap u w B) := by
  intro p ne
  by_cases h : p∈u::v::w::L
  · exact h
  simp only [List.mem_cons,not_or] at h
  have u' : A p ≠ B p := by simpa [swap,exchange,h.1,h.2.1,h.2.2.1] using ne
  exact False.elim (h.2.2.2 (cover _ u'))

theorem update (cover : diff L A B) (a : Nat → Nat) (n z r i : Nat) :
    ∃ K, diff K (take n r i A) (take n r (next a z r i) B) ∧ K.length=L.length+3*fee a z r i := by
  rw [next,fee]
  split
  · exact ⟨_,two_swaps cover _ _ _,by simp⟩
  exact ⟨_,same_swap cover _ _,by simp⟩

theorem agree_step (a : Regular n A) (x : Regular n X) (e : agree n (r+1) A X)
    (h : r<n*n) : agree n r (take n r (lookup n r A X) A) X := by
  obtain ⟨lim,eq⟩ := lookup_ok a x e h
  have w : take n r r X=X := by funext y;simp [take,swap,exchange];split <;> simp_all
  have k := take_agree e h lim (Nat.lt_succ_self r) eq
  rwa [w] at k

theorem valid (a : Regular n A) (b : Regular n B) (x : Regular n X)
    (h : r≤n*n) (e : agree n r A X) (p : 0<score n f r B) (hz : 0<z) (cover : diff L A B) :
    let t := plan n z f r A B X
    Regular n t.2 ∧ f t.2=0 ∧ ∃ K, diff K X t.2 ∧ K.length≤L.length+3*t.1 := by
  induction r generalizing A B L with
  | zero =>
    have eq := agree_zero a x e
    subst A
    have p0 : f B=0 := by change 0<1-f B at p;omega
    exact ⟨b,p0,L,cover,Nat.le_refl _⟩
  | succ r ih =>
    let i := lookup n r A X
    let g := row n f r B
    have hi : i<r+1 := (lookup_ok a x e h).1
    obtain ⟨K,w,l⟩ := update cover g n z r i
    obtain ⟨ok,free,J,fin,bound⟩ := ih (take_ok a h hi)
      (take_ok b h (next_lt g z hi)) (by omega) (agree_step a x e h) (step_pos p hz i) w
    refine ⟨ok,free,J,fin,?_⟩
    change J.length≤L.length+3*(fee g z r i+
      (plan n z f r (take n r i A) (take n r (next g z r i) B) X).1)
    omega

def output (n z : Nat) (f : Board → Nat) (X : Board) :=
  plan n z f (n*n) id id X

theorem nearby (x : Regular n X) (p : 0<score n f (n*n) id) (hz : 0<z) :
    let t := output n z f X
    Regular n t.2 ∧ f t.2=0 ∧ ∃ K, diff K X t.2 ∧ K.length≤3*t.1 := by
  have t := valid (regular_id n) (regular_id n) x (Nat.le_refl _)
    (fun _ h k => by omega) p hz (L:=[]) (fun _ ne => False.elim (ne rfl))
  simpa only [output,List.length_nil,Nat.zero_add] using t

#print axioms valid
#print axioms nearby
end BoardSpread.Steer

