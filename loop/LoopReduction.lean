-- 标准单位步主归约。图、盘及逐步操作均为显式对象。
import LoopBoard
import LoopSelect
import LoopTour
namespace LoopLock

def graphRows (vs : List Int) (cap : Nat) := marks 0 (vs.length*cap)
def graphOwn (vs : List Int) (cap : Nat) := owners 0 cap vs
def graphBits (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) :=
  fun r => vec n (slots vs es cap) (graphOwn vs cap r)

def graphBoard (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) : Board :=
  puzzle n (graphRows vs cap) (graphBits n vs es cap)

def graphWord (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (pi : List Int) : Word :=
  route n (graphRows vs cap) (graphOwn vs cap) (vec n (slots vs es cap)) zeroVec pi

-- 选择该边长可成线性边长归约，若要求另一种奇偶，加一也成立。
def side (vs : List Int) (cap : Nat) : Int :=
  3*((vs.length*cap : Nat) : Int)+1

theorem side_size {n : Int} {vs : List Int} {cap : Nat}
    (h : side vs cap ≤ n) : 0 < n ∧ 3*((vs.length*cap : Nat) : Int)+1 ≤ n := by
  unfold side at h
  have pos := Int.ofNat_nonneg (vs.length*cap)
  omega

theorem columns_fit {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) : ((slots vs es cap).length : Int) ≤ n := by
  have t := slots_size g
  unfold side at h
  omega

theorem graph_layout {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (h : side vs cap ≤ n) :
    Layout n 1 (graphRows vs cap) (indices (slots vs es cap).length) (graphBits n vs es cap) :=
  marks_layout h _ _

theorem graph_reaches {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (h : side vs cap ≤ n) :
    Reaches n (graphBoard n vs es cap) w ↔
    Realizes n (graphRows vs cap) (graphBits n vs es cap) w := by
  exact reaches_iff (side_size h).1 (fun _ => vec_period _ _ _)
    (layout_separates (graph_layout h))

theorem order_self {vs : List Int} (d : distinct vs) : Order vs vs :=
  ⟨d,fun _ => Iff.rfl⟩

theorem graph_lift {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs pi) :
    let w := graphWord n vs es cap pi
    Legal n w ∧ Reaches n (graphBoard n vs es cap) w ∧
    (w.length : Int)=charge vs.length cap (pieces es pi) := by
  have built := build_route (side_size h).1 (vec_binary n (slots vs es cap))
      (vec_period n (slots vs es cap)) (actual_bundle 0 cap vs)
      (marks_diff _ _) ord (graph_layout h)
  exact ⟨built.1,(graph_reaches h).mpr built.2.1,
    built.2.2.trans (order_cost g (columns_fit g h) ord)⟩

theorem graph_perm {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) : BoardPerm n (graphBoard n vs es cap) :=
  (graph_lift g h (order_self g.points)).2.1.perm (side_size h).1

theorem graph_solve {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs pi) :
    let w := undo (graphWord n vs es cap pi)
    Legal n w ∧ Solves n (graphBoard n vs es cap) w ∧
    (w.length : Int)=charge vs.length cap (pieces es pi) := by
  have t := graph_lift g h ord
  refine ⟨t.1.undo_legal,t.2.1.solve,?_⟩
  rw [undo_len]; exact t.2.2

theorem graph_read {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n)
    (valid : Legal n w) (done : Reaches n (graphBoard n vs es cap) w) :
    ∃ pi, Order vs pi ∧ charge vs.length cap (pieces es pi) ≤ (w.length : Int) := by
  by_cases long : 3*((vs.length*cap : Nat) : Int) ≤ (w.length : Int)
  · refine ⟨vs,order_self g.points,?_⟩
    have b := pieces_le es vs
    rw [charge]; omega
  · have nn := (side_size h).2
    have sn := columns_fit g h
    have sz : (indices (slots vs es cap).length).length ≤ (graphRows vs cap).length := by
      have e := slots_size g
      rw [indices_len,graphRows,marks_size]; omega
    have c := g.cap_ge
    obtain ⟨chosen,extra,bad,pick⟩ :=
      chooseRows (actual_bundle 0 cap vs) (by omega) g.points
        (marks_diff _ _) (fun r => clean n r 1 w)
    have res := decode (by omega) (by omega) sz (graph_layout h) (marks_diff _ _)
      valid.row ((graph_reaches h).mp done) (pick.selection g sn)
    have ord := pick.rescan res.1 res.2.1
    refine ⟨_,ord,?_⟩
    have bound := res.2.2
    unfold graphBits graphOwn graphRows at bound
    rw [tour_map,order_cost g sn ord] at bound
    exact bound

theorem graph_decode {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n)
    (valid : Legal n w) (done : Solves n (graphBoard n vs es cap) w) :
    ∃ pi, Order vs pi ∧ charge vs.length cap (pieces es pi) ≤ (w.length : Int) := by
  have dec := graph_read g h valid.undo_legal (done.reach (graph_perm g h))
  rw [undo_len] at dec
  exact dec

#print axioms graph_perm
#print axioms graph_solve
#print axioms graph_decode
end LoopLock
