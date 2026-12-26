-- SPDX-License-Identifier: MIT
-- 复用单位步译码的同时读取引理，保留实际左移数支付未读的行。
import UncertainPick
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

theorem charge_trace {n t : Int} {w : Word} {rows cols chosen bad : List Int}
    {x : Int → Int → Int}
    (hn : 2*t < n) (short : (w.length : Int)+1 < n)
    (size : cols.length ≤ rows.length)
    (lay : Layout n t rows cols x) (diff : distinct rows)
    (valid : validRows n w) (done : Realizes n rows x w)
    (sel : Selection n t rows x w chosen [] bad) :
    distinct (scan chosen w) ∧ (∀ r, r ∈ scan chosen w ↔ r ∈ chosen) ∧
    (rows.length : Int) + 2*(bad.length : Int) + tour n x (scan chosen w) ≤ (w.length : Int) := by
  have pos := lay.positive
  have natn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  have net := tight_rows short size lay diff done
  have zero := tight_cols (by omega) (by omega) done
  have once : ∀ r, r ∈ chosen → occ r true w = 1 := by
    intro r hr
    have e := sel.picked r hr
    exact occurs_once lay valid net e.1 e.2
  have nodup := scan_distinct (chosen:=chosen) (w:=w)
    (fun r hr => by rw [once r hr]; omega)
  have scan_iff : ∀ r, r ∈ scan chosen w ↔ r ∈ chosen := by
    intro r
    constructor
    · exact fun h => (scan_mem.mp h).1
    · intro hr
      exact scan_mem.mpr ⟨hr,occ_positive.mp (by rw [once r hr]; omega)⟩
  refine ⟨nodup,scan_iff,?_⟩
  have perCol : ∀ c, 0 ≤ c → c<n →
      trip (fun r => x r c) 0 (scan chosen w) ≤ cost n c w := by
    intro c hl hu
    by_cases cheap : cost n c w ≤ 2*t+1
    · have rd := read_at hn lay valid done net zero sel.picked cheap
      exact trip_cheap rd (by rw [zero,Int.add_zero])
    · have le := mass_subset (fun r => x r c) nodup (fun r hr => (scan_iff r).mp hr)
      have l := sel.sparse c hl hu
      have u := trip_sparse (Int.le_trans le l)
      omega
  have v := total_le (k:=n.toNat) (fun c g l => perCol c g (by omega))
  rw [total_cost (by omega)] at v
  have a := dirty_le lay sel.diff sel.subset sel.dirty
  have b := budget (by omega) diff lay.canonical valid net
  unfold tour; omega

theorem Sample.selection {c b : List Int} {k : Nat} {w : Word}
    (p : Sample G (fun r => LoopLock.clean G.side r 1 w) c b k) (x : I → Bool) :
    Selection G.side 1 G.rows (G.paint x) w c [] b := by
  refine ⟨p.free,fun j _ _ => vec_mass _ _ p.once j,fun j a => (p.charge _ a).2,
    fun j a => (p.charge _ a).1,p.clean,?_⟩
  simp [mass,total_zero]; omega

theorem Sample.read {c b r : List Int} {k : Nat} {good : Int → Prop}
    (p : Sample G good c b k) (d : distinct r) (e : ∀ i, i∈r ↔ i∈c) :
    Order (c.map G.own) (r.map G.own) :=
  ⟨distinct_map d (fun i j hi hj => map_inj p.once i j ((e _).mp hi) ((e _).mp hj)),
     map_equiv e⟩

theorem read_short (h : G.Sound) (m : G.light) (x : I → Bool)
    {w : Word} (legal : Legal G.side w) (done : Reaches G.side (G.board x) w)
    (few : (w.length : Int)<G.K+2) :
    G.K≤(w.length : Int) ∧ Hamiltonian G.vs (G.edges x) := by
  have g := (side_bound h).1
  have z := cost_bound h
  have size : (indices G.size).length≤G.rows.length := by
    rw [indices_len,rows,marks_size]; exact fits h m
  obtain ⟨c,b,k,p⟩ := sample h (fun r => clean G.side r 1 w)
  obtain ⟨d,e,a⟩ := charge_trace (by omega) (by omega) size (G.design x)
    (marks_diff _ _) legal.row ((realizes h x w).mp done) (p.selection x)
  let pi := (scan c w).map G.own
  have eq : Order (c.map G.own) pi := p.read d e
  have sub : ∀ i, i∈pi → i∈G.vs := by
    intro i mi
    obtain ⟨r,rh,rfl⟩ := List.mem_map.mp ((eq.members i).mp mi)
    exact owned G (p.free _ rh).1
  unfold paint at a
  rw [tour_map, walk_cost h x (columns h m) eq.diff sub, rows,marks_size] at a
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

#print axioms read_short
end LoopLock.Family.Net

