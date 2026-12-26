-- 正规形的充分性。按任意最短竖直段连接所有横步，逐格作用与精确费用同时成立。
import LoopStraight
namespace LoopLock.Normal
open Step LoopLock.Sharp

variable {n : Int} {x : Int → Int → Int} {rows : List Int} {w v : Word}
    {y z : Int → Int}

theorem vy_periodic (n c : Int) (w : Word) : vy n (c%n) w=vy n c w := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s <;> simp [vy,dy,ih,Int.emod_emod]

theorem Straight.effect (v : Straight n y z w) (hn : 0<n)
    (p : periodic n y) (q : periodic n z) (c : Int) : y c+vy n c w=z c := by
  have e := (v.2 (c%n) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos c hn)).1
  rw [p,vy_periodic,q] at e
  exact e

theorem Canonical.plan (ok : Canonical n rows x y w) (hn : 0<n)
    (p : periodic n y) (q : ∀ i, periodic n (x i)) (d : distinct (scan rows w)) :
    Plan n x y (scan rows w) w := by
  induction ok with
  | @finish v y a =>
    rw [no_read a.1]
    have u : Plan n x zeroVec [] [] := Plan.stop (fun _ => rfl)
    have t := u.prefixV a.1 (a.effect hn p (period_zero n))
    rw [List.append_nil] at t
    exact t
  | @follow v y r w m a _ ih =>
    rw [scan_join,no_read a.1,List.nil_append,scan,if_pos m] at d ⊢
    have t := Plan.horizontal d.1 (fun i => rfl) (ih (q r) d.2)
    exact t.prefixV a.1 (a.effect hn p (q r))

theorem drop_vertical (a : Vertical v) (w : Word) : hori (v++w)=hori w := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    cases s with
    | H i d => exact False.elim (a i d (List.mem_cons_self _ _))
    | V c d => exact ih (fun i b m => a i b (List.mem_cons.mpr (Or.inr m)))

theorem Canonical.hor (ok : Canonical n rows x y w) : hori w=(scan rows w).length := by
  induction ok with
  | @finish v _ a =>
    have e := drop_vertical a.1 []
    rw [List.append_nil] at e
    rw [no_read a.1,e]; rfl
  | @follow v _ r w m a _ ih =>
    rw [scan_join,no_read a.1,List.nil_append,scan,if_pos m,
      drop_vertical a.1,hori,ih,List.length_cons]
    omega

theorem Canonical.paid (ok : Canonical n rows x y w) (c : Int) (lo : 0≤c) (hi : c<n) :
    cost n c w=trip (fun r => x r c) (y c) (scan rows w) := by
  induction ok with
  | finish a =>
    rw [no_read a.1,trip]
    simpa [zeroVec] using (a.2 c lo hi).2
  | follow m a _ ih =>
    rw [scan_join,no_read a.1,List.nil_append,scan,if_pos m,
      cost_append,cost,ih,(a.2 c lo hi).2,trip]
    simp [hit]

variable {vs : List Int} {es : List Slot} {cap : Nat}

structure NormalWord (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (w : Word) : Prop where
  legal : Legal n w
  each : Order (graphRows vs cap) (scan (graphRows vs cap) w)
  route : Canonical n (graphRows vs cap) (graphBits n vs es cap) zeroVec w
  order : Order vs (orderOf vs cap w)
  optimal : pieces es (orderOf vs cap w)=pc vs es

theorem NormalWord.reaches (t : NormalWord n vs es cap w) (h : side vs cap≤n) :
    Reaches n (graphBoard n vs es cap) w := by
  have plan := t.route.plan (side_size h).1 (period_zero n)
    (fun i => vec_period _ _ _) t.each.diff
  have lay := graph_layout (es:=es) h
  exact (graph_reaches h).mpr ((realize_plan (lay.reorder t.each) plan).reorder t.each)

theorem NormalWord.length (t : NormalWord n vs es cap w) (g : Graph vs es cap)
    (h : side vs cap≤n) : (w.length : Int)=charge vs.length cap (pc vs es) := by
  have z := order_cost g (columns_fit g h) t.order
  rw [t.optimal] at z
  have p := (side_size h).1
  have vertEq : (vert w : Int)=travel n (vec n (slots vs es cap)) zeroVec (orderOf vs cap w) := by
    rw [←total_cost p]
    apply total_ext
    intro c l r
    rw [Int.toNat_of_nonneg (Int.le_of_lt p)] at r
    rw [t.route.paid _ l r,orderOf,squash_trip,sequence,←trip_map]
    rfl
  rw [←count_moves,Int.ofNat_add,t.route.hor,t.each.len (marks_diff _ _),vertEq]
  exact z

theorem NormalWord.opt (t : NormalWord n vs es cap w) (g : Graph vs es cap)
    (h : side vs cap≤n) : Optimal n (graphBoard n vs es cap) (undo w) := by
  refine ⟨t.legal.undo_legal,(t.reaches h).solve,?_⟩
  intro v l s
  have u := graph_lower g h l s
  have := t.length g h
  rw [undo_len]; omega

#print axioms NormalWord.opt
end LoopLock.Normal

namespace LoopLock.Normal
open LoopLock.Compare LoopLock.Sharp Step
variable {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}

theorem normal_of_optimum (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (pr : Private vs es cap) (short : charge vs.length cap (pc vs es)<n)
    (opt : Optimal n (graphBoard n vs es cap) (undo w)) : NormalWord n vs es cap w := by
  have l := opt.1.undo_legal
  have s := opt.2.1.reach (graph_perm g h)
  rw [undo_undo] at l s
  have len := optimal_charge g h opt
  rw [undo_len] at len
  have t := clean_optimal g h m pr l s (by omega) len
  have nn : 2≤n := by
    have := (side_size h).2
    have := Nat.mul_le_mul m g.cap_ge
    omega
  have k := t.itinerary g pr h nn l s len
  have a : Exact n (graphRows vs cap) (graphBits n vs es cap) zeroVec w :=
    ⟨fun _ _ => t.horiz l,fun _ u v => t.read_all h nn l s ⟨u,v⟩,
      fun i _ _ => by simp [zeroVec,t.zero],k.paid⟩
  refine ⟨l,?_,a.shape,k.ordered,k.optimal⟩
  have once := fun i (t' : i ∈ graphRows vs cap) => t.one h l t'
  refine ⟨scan_distinct (fun i m => by rw [once i m]; omega),?_⟩
  intro i
  rw [scan_mem]
  exact ⟨And.left,fun m => ⟨m,occ_positive.mp (by rw [once _ m]; decide)⟩⟩

theorem canonical_iff (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (pr : Private vs es cap) :
    Optimal n (graphBoard n vs es cap) (undo w) ↔ NormalWord n vs es cap w := by
  have le := h
  have bound := Nat.le_trans (pc_le g.points es (order_self g.points)) (pieces_le es vs)
  have short : charge vs.length cap (pc vs es)<n := by unfold side at h; unfold charge; omega
  exact ⟨normal_of_optimum g le m pr short,fun t => t.opt g le⟩

theorem canonical_solution (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (pr : Private vs es cap) :
    Optimal n (graphBoard n vs es cap) w ↔ NormalWord n vs es cap (undo w) := by
  rw [←canonical_iff g h m pr,undo_undo]

#print axioms canonical_iff
#print axioms canonical_solution
end LoopLock.Normal
