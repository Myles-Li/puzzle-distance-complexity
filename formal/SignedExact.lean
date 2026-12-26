-- SPDX-License-Identifier: MIT
-- 任意短解反推图中有路，两个可能距离相差恰两步。
import SignedPick
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}


theorem wideRead_short (h : G.Sound) (m : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    {w : Word} (legal : Legal G.wideSide w) (done : Reaches G.wideSide (G.wideBoard x) w)
    (few : (w.length : Int)<G.K+2) :
    G.K≤(w.length : Int) ∧ Hamiltonian G.vs (G.edges x) := by
  have g := (wideSide_bound h).1
  have z := wideCost_bound h
  have size : (indices G.size).length≤G.wideRows.length := by
    rw [indices_len,wideRows,bands_size]; exact fits h m
  obtain ⟨c,b,k,p⟩ := wideSample h (fun r => clean G.wideSide r 2 w)
  obtain ⟨d,e,a⟩ := Ternary.charge_trace (by decide) (by omega) (by omega) size (G.wideDesign x)
    (bands_diff _ _) legal.row ((wideRealizes h x w).mp done) (p.selection x)
  let pi := (scan c w).map G.wideOwn
  have eq : Order (c.map G.wideOwn) pi := p.read d e
  have sub : ∀ i, i∈pi → i∈G.vs := by
    intro i mi
    obtain ⟨r,rh,rfl⟩ := List.mem_map.mp ((eq.members i).mp mi)
    exact wideOwned G (p.free _ rh).1
  unfold widePaint at a
  rw [tour_map, signed_walk_cost h zalt x (wideColumns h m) eq.diff sub, wideRows,bands_size] at a
  have charge := p.sum
  rw [←reorder p.once eq] at charge
  change (G.H : Int)+2*(b.length : Int)+(2*isum G.earn pi+2*(pieces (G.edges x) pi : Int))≤_ at a
  have bound : k+pieces (G.edges x) pi≤1 := by
    unfold K at few
    omega
  have len : pi.length=c.length := (eq.len p.once).trans (List.length_map _ _)
  have many := p.many
  have hg := h.large
  have min := pieces_pos (show 0<pi.length by omega) (G.edges x)
  have path := (pieces_one _ _).mp (show pieces (G.edges x) pi=1 by omega)
  have all := h.necessary x pi eq.diff sub
    (fun i hi => (eq.members _).mpr (p.kept (by omega) i hi)) path
  refine ⟨?_,pi,all,path⟩
  unfold K
  omega

theorem wideLower (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    {w : Word} (legal : Legal G.wideSide w) (done : Solves G.wideSide (G.wideBoard x) w)
    (few : (w.length : Int)<G.K+2) :
    G.K≤(w.length : Int) ∧ Hamiltonian G.vs (G.edges x) := by
  have r := wideRead_short h a zalt x legal.undo_legal (done.reach (wideValid h a zalt x))
  rw [undo_len] at r
  exact r few

theorem wideUpper2 (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool) :
    AtMost G.wideSide (G.wideBoard x) (G.K+2) := by
  obtain ⟨pi,ord,p⟩ := h.backup x
  obtain ⟨v,w,l⟩ := wideSlide h a zalt x ord
  exact ⟨_,v,w,by omega⟩

theorem wideSolves (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool) :
    Reachable G.wideSide (G.wideBoard x) := by
  obtain ⟨w,p,q,_⟩ := wideUpper2 h a zalt x
  exact ⟨_,w,p,q,rfl⟩

theorem wideUpper1 (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    (sat : Hamiltonian G.vs (G.edges x)) :
    AtMost G.wideSide (G.wideBoard x) G.K := by
  obtain ⟨pi,ord,p⟩ := sat
  obtain ⟨v,w,l⟩ := wideSlide h a zalt x ord
  rw [(pieces_one _ _).mpr p] at l
  exact ⟨_,v,w,by omega⟩

theorem wideBelow (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool) :
    AtMost G.wideSide (G.wideBoard x) G.K ↔ Hamiltonian G.vs (G.edges x) := by
  refine ⟨?_,wideUpper1 h a zalt x⟩
  rintro ⟨w,p,q,b⟩
  exact (wideLower h a zalt x p q (by omega)).2

theorem wideLow (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    (sat : Hamiltonian G.vs (G.edges x)) : Takes G.wideSide (G.wideBoard x) G.K := by
  refine ⟨wideUpper1 h a zalt x sat,?_⟩
  intro w p q
  by_cases s : (w.length : Int)<G.K+2
  · exact (wideLower h a zalt x p q s).1
  omega

theorem wideHigh (h : G.Sound) (a : G.light) (zalt : ∀ i, G.dest i false≠G.dest i true) (x : I → Bool)
    (unsat : ¬ Hamiltonian G.vs (G.edges x)) : Takes G.wideSide (G.wideBoard x) (G.K+2) := by
  refine ⟨wideUpper2 h a zalt x,?_⟩
  intro w p q
  have n := mt (fun s => (wideLower h a zalt x p q s).2) unsat
  omega


#print axioms wideHigh
#print axioms wideLow
#print axioms wideBelow
end LoopLock.Family.Net

