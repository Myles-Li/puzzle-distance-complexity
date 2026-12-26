-- 加强短词下界。若少于二段阈值，所有顶点都必须有干净副本，每列最多富余一步。
import LoopReader
namespace LoopLock.Sharp
open LoopLock

theorem partial_tour {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n)
    (d : distinct pi) (sub : ∀ i, i ∈ pi → i ∈ vs) :
    travel n (vec n (slots vs es cap)) zeroVec pi =
      2*((pi.length*cap : Nat) : Int)-2*(pi.length : Int)+2*(pieces es pi : Int) := by
  cases pi with
  | nil =>
    rw [travel_nil]
    have z : norm 0=0 := by decide
    simp [weight,zeroVec,pieces,z,total_zero]
  | cons v pi =>
    have hv := sub _ (List.mem_cons_self _ _)
    rw [travel_cons,delta_zero,vec_weight ge,slots_degree g hv,
        travel_from g ge d sub,List.length_cons,Nat.succ_mul]
    simp only [pieces]
    omega

theorem one_slack {k : Nat} {f g : Int → Int}
    (all : ∀ c, 0≤c → c<(k : Int) → f c ≤ g c)
    (gap : total k g < total k f+2) {i : Int} (lo : 0≤i) (hi : i<(k : Int)) :
    g i≤f i+1 := by
  by_cases e : g i≤f i+1
  · exact e
  · have t : total k (fun c => f c+2*indicator i c) ≤ total k g := by
      apply total_le
      intro c a b
      by_cases eq : c=i
      · subst c; simp [indicator]; omega
      · simpa [indicator,eq] using all c a b
    rw [total_add,total_double,total_indicator lo hi] at t
    change total k f+2*1≤total k g at t
    omega

theorem short_size {n : Int} {vs : List Int} {cap : Nat} {w : Word}
    (m : 2≤vs.length) (h : side vs cap ≤ n)
    (short : (w.length : Int) < charge vs.length cap 2) : (w.length : Int)+1<n := by
  unfold side at h
  unfold charge at short
  omega

-- 把任意少于二段阈值的真实字投影到一条 Hamilton 路。轨迹和费用均针对同一选择。
theorem short_scan {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)<charge vs.length cap 2) :
    ∃ chosen,
      let pi := (scan chosen w).map (graphOwn vs cap)
      Order vs pi ∧ path es pi ∧
      ∀ c, 0≤c → c<n →
        cost n c w ≤ trip (fun i => vec n (slots vs es cap) i c) 0 pi+1 ∧
        vy n c w=0 ∧
        (cost n c w≤3 → Reads n c (fun r => graphBits n vs es cap r c) chosen 0 w) := by
  have short := short_size m h few
  have pos := (side_size h).1
  have nn := (side_size h).2
  have nn' : 2*1<n := by
    have u := Nat.mul_le_mul m g.cap_ge
    omega
  have natn := Int.toNat_of_nonneg (show 0≤n by omega)
  have sn := columns_fit g h
  have sz : (indices (slots vs es cap).length).length ≤ (graphRows vs cap).length := by
    have e := slots_size g
    rw [indices_len,graphRows,marks_size]; omega
  have c := g.cap_ge
  obtain ⟨chosen,extra,bad,pick⟩ :=
    chooseRows (actual_bundle 0 cap vs) (by omega) g.points
      (marks_diff _ _) (fun r => clean n r 1 w)
  have lay := graph_layout (es:=es) h
  have sol := (graph_reaches h).mp done
  have sel := pick.selection g sn
  have res := decode nn' short sz lay (marks_diff _ _) legal.row sol sel
  have ord := pick.rescan res.1 res.2.1
  have net := tight_rows short sz lay (marks_diff _ _) sol
  have zero := tight_cols (by omega) (by omega) sol
  have budget' := budget (by omega) (marks_diff _ _) lay.canonical legal.row net
  have dirt := dirty_le lay sel.diff sel.subset sel.dirty
  let pi := (scan chosen w).map (graphOwn vs cap)
  have per : ∀ i, 0≤i → i<(n.toNat : Int) →
      trip (fun j => vec n (slots vs es cap) j i) 0 pi ≤ cost n i w := by
    intro i a b
    rw [natn] at b
    dsimp only [pi]
    rw [←trip_map]
    by_cases cheap : cost n i w ≤ 2*1+1
    · have rd := read_at nn' lay legal.row sol net zero sel.picked cheap
      exact trip_cheap rd (by rw [zero,Int.add_zero])
    · have le := mass_subset (fun r => graphBits n vs es cap r i) res.1
        (fun r hr => (res.2.1 r).mp hr)
      have t : mass (fun r => graphBits n vs es cap r i) chosen ≤ 2 := sel.sparse i a b
      have u := trip_sparse (Int.le_trans le t)
      unfold graphBits at u
      omega
  have tourLe : travel n (vec n (slots vs es cap)) zeroVec pi ≤ (vert w : Int) := by
    have e := total_le per
    rw [total_cost pos] at e
    exact e
  rw [List.map_append] at ord
  have d := (distinct_cat.mp ord.diff).1
  have sub : ∀ i, i ∈ pi → i ∈ vs := fun i hi =>
    (ord.members i).mp (mem_cat.mpr (Or.inl hi))
  have val := partial_tour g sn (pi:=pi) d sub
  have lengths : pi.length+extra.length=vs.length := by
    have e := ord.len g.points
    rw [List.length_append,List.length_map,List.length_map] at e
    rw [show pi=(scan chosen w).map (graphOwn vs cap) from rfl,List.length_map]
    exact e
  have mult : pi.length*cap+extra.length*cap=vs.length*cap := by
    rw [←Nat.add_mul,lengths]
  have szbad := pick.count
  rw [marks_size] at budget'
  unfold charge at few
  have pp : 0 < pi.length := by
    by_cases em : pi.length=0
    · rw [em,Nat.zero_mul] at mult
      omega
    · omega
  have ppos := pieces_pos pp es
  have all : extra.length=0 := by omega
  have one : pieces es pi=1 := by omega
  have gap : total n.toNat (fun i => cost n i w) <
      total n.toNat (fun i => trip (fun j => vec n (slots vs es cap) j i) 0 pi)+2 := by
    rw [total_cost pos]
    change (vert w : Int)<travel n (vec n (slots vs es cap)) zeroVec pi+2
    omega
  have nil : extra=[] := by
    cases extra with
    | nil => rfl
    | cons _ _ => rw [List.length_cons] at all; omega
  rw [nil,List.map_nil,List.append_nil] at ord
  refine ⟨chosen,ord,(pieces_one _ _).mp one,?_⟩
  intro i a b
  exact ⟨one_slack per gap a (by omega),zero i,
    fun le => read_at nn' lay legal.row sol net zero sel.picked le⟩

#print axioms short_scan
end LoopLock.Sharp
