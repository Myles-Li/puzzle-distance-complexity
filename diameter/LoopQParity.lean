-- SPDX-License-Identifier: MIT
-- 独立审查。奇数盘上不能用置换奇偶性排除 K+1，但短词的逐行逐列净量能做到。
import SignedExact
namespace LoopLock.Audit
open Step Family.Net
set_option maxHeartbeats 900000

theorem twice (w : Word) : (w.map transpose).map transpose=w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [transpose,ih]

theorem turnValid {n : Int} {w : Word} (a : Legal n w) :
    validRows n (w.map transpose) := by
  intro i b h
  obtain ⟨s,m,e⟩ := List.mem_map.mp h
  cases s with
  | H j d => cases e
  | V j d =>
    cases e
    exact a.col _ _ m

theorem vert_pair {n : Int} {w : Word} (pos : 0≤n) (a : Legal n w)
    (z : ∀ c, vy n c w=0) :
    vert w=2*(leftRows (w.map transpose)).length := by
  have eq : ∀ i, 0≤i → i<n →
      vx n i (w.map transpose)=if i ∈ ([] : List Int) then 1 else 0 := by
    intro i _ _
    rw [vx,twice,z,if_neg (by simp)]
  have b := budget (rows:=[]) pos trivial (by simp) (turnValid a) eq
  have c := count_moves (w.map transpose)
  rw [List.length_nil] at b
  unfold vert
  omega

theorem short_form {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (short : (w.length : Int)+1<n)
    (size : cols.length≤rows.length) (lay : Signed n t rows cols x)
    (diff : distinct rows) (valid : Legal n w) (done : Realizes n rows x w) :
    w.length=rows.length+2*((leftRows w).length+(leftRows (w.map transpose)).length) := by
  have net := Ternary.tight_rows short size lay diff done
  have zero := tight_cols (by omega) (by omega) done
  have f := vert_pair (by omega) valid zero
  have h := budget (by omega) diff lay.canonical valid.row net
  omega

variable {I : Type} {G : Family.Net I} {x : I → Bool} {w : Word}

theorem forced_parity (h : G.Sound) (m : G.light) (a : Legal G.wideSide w)
    (sol : Reaches G.wideSide (G.wideBoard x) w)
    (short : (w.length : Int)+1<G.wideSide) :
    (w.length : Int)%2=G.K%2 := by
  have size : (indices G.size).length≤G.wideRows.length := by
    rw [indices_len,wideRows,bands_size]
    exact fits h m
  have e := short_form short size (G.wideDesign x) (bands_diff _ _) a
    ((wideRealizes h x _).mp sol)
  rw [wideRows,bands_size] at e
  unfold K
  omega

theorem if_short (h : G.Sound) (m : G.light)
    (apart : ∀ i, G.dest i false≠G.dest i true) (a : Legal G.wideSide w)
    (sol : Solves G.wideSide (G.wideBoard x) w)
    (few : (w.length : Int)<G.K+2) :
    (w.length : Int)=G.K ∧ Hamiltonian G.vs (G.edges x) := by
  have b := wideLower h m apart x a sol few
  have t := wideCost_bound h
  have z := sol.reach (wideValid h m apart x)
  have c := forced_parity h m a.undo_legal z (by rw [undo_len]; omega)
  rw [undo_len] at c
  exact ⟨by omega,b.2⟩

end LoopLock.Audit
#print axioms LoopLock.Audit.vert_pair
#print axioms LoopLock.Audit.short_form
#print axioms LoopLock.Audit.forced_parity
#print axioms LoopLock.Audit.if_short
