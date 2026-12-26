-- 标准单位步图归约的值等式、阈值判定和给定步字最优性判定。
import LoopCover
import LoopReduction
namespace LoopLock

def Feasible (n : Int) (P : Board) (k : Nat) : Prop :=
  ∃ w, Legal n w ∧ Solves n P w ∧ w.length=k

def AtMost (n : Int) (P : Board) (k : Int) : Prop :=
  ∃ w, Legal n w ∧ Solves n P w ∧ (w.length : Int) ≤ k

def Optimal (n : Int) (P : Board) (w : Word) : Prop :=
  Legal n w ∧ Solves n P w ∧ ∀ v, Legal n v → Solves n P v → w.length ≤ v.length

def Reachable (n : Int) (P : Board) : Prop := ∃ k, Feasible n P k

-- 不对不可达盘约定距离。reach 参数只保证集合非空。
noncomputable def distance (n : Int) (P : Board) (_reach : Reachable n P) : Nat :=
  least (Feasible n P)

theorem graph_reachable {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) : Reachable n (graphBoard n vs es cap) := by
  have a := graph_solve g h (order_self g.points)
  exact ⟨_,_,a.1,a.2.1,rfl⟩

theorem graph_lower {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n)
    (legal : Legal n w) (sol : Solves n (graphBoard n vs es cap) w) :
    charge vs.length cap (pc vs es) ≤ (w.length : Int) := by
  obtain ⟨pi,ord,e⟩ := graph_decode g h legal sol
  have p := pc_le g.points es ord
  unfold charge at *
  omega

theorem graph_optimal {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs pi) :
    Optimal n (graphBoard n vs es cap) (undo (graphWord n vs es cap pi))
      ↔ pieces es pi = pc vs es := by
  have a := graph_solve g h ord
  have len := a.2.2
  constructor
  · intro opt
    obtain ⟨other,ord',eq⟩ := pc_order g.points es
    have b := graph_solve g h ord'
    have best := opt.2.2 _ b.1 b.2.1
    have other_len := b.2.2
    have lo := pc_le g.points es ord
    rw [eq] at other_len
    unfold charge at len other_len
    omega
  · intro eq
    refine ⟨a.1,a.2.1,?_⟩
    intro v legal sol
    have best := graph_lower g h legal sol
    rw [eq] at len
    omega

theorem graph_distance {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) :
    (distance n (graphBoard n vs es cap) (graph_reachable g h) : Int) =
      (3*(cap : Int)-2)*(vs.length : Int)+2*(pc vs es : Int) := by
  rw [←charge_factor]
  have s := least_spec (p:=Feasible n (graphBoard n vs es cap)) (graph_reachable g h)
  obtain ⟨w,legal,sol,len⟩ := s.1
  have lower := graph_lower g h legal sol
  obtain ⟨pi,ord,eq⟩ := pc_order g.points es
  have a := graph_solve g h ord
  have upper := s.2 _ ⟨_,a.1,a.2.1,rfl⟩
  have u := a.2.2
  rw [eq] at u
  unfold distance
  omega

theorem graph_threshold {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (k : Int) :
    AtMost n (graphBoard n vs es cap) k ↔ charge vs.length cap (pc vs es) ≤ k := by
  constructor
  · rintro ⟨w,legal,sol,e⟩
    exact Int.le_trans (graph_lower g h legal sol) e
  · intro e
    obtain ⟨pi,ord,eq⟩ := pc_order g.points es
    have a := graph_solve g h ord
    refine ⟨_,a.1,a.2.1,?_⟩
    rw [a.2.2,eq]; exact e

theorem hamilton_reduction {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (hm : 0 < vs.length) :
    AtMost n (graphBoard n vs es cap) ((3*(cap : Int)-2)*(vs.length : Int)+2)
      ↔ Hamiltonian vs es := by
  rw [graph_threshold g h,←pc_hamilton g.points hm,charge_factor]
  obtain ⟨pi,ord,e⟩ := pc_order g.points es
  have p := pieces_pos (pi:=pi) (by rw [ord.len g.points]; exact hm) es
  omega

-- 若给出一份恰两段的已知点序，验证这份显式解最优等价于否定 Hamilton 路。
theorem two_piece_optimal {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs pi)
    (two : pieces es pi=2) :
    Optimal n (graphBoard n vs es cap) (undo (graphWord n vs es cap pi))
      ↔ ¬ Hamiltonian vs es := by
  have hm : 0 < vs.length := by
    have e := pieces_le es pi
    rw [ord.len g.points] at e
    omega
  have top := pc_le g.points es ord
  obtain ⟨other,o,e⟩ := pc_order g.points es
  have p := pieces_pos (pi:=other) (by rw [o.len g.points]; exact hm) es
  rw [graph_optimal g h ord,←pc_hamilton g.points hm]
  omega

#print axioms graph_distance
#print axioms graph_threshold
#print axioms hamilton_reduction
#print axioms graph_optimal
#print axioms two_piece_optimal
end LoopLock
