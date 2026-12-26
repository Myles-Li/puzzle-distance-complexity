-- 允许最优字漏掉若干整组干净行。每个漏点须精确抵掉增加的一段。
import LoopEndpoint
namespace LoopLock.Compare
open LoopLock.Sharp Step

theorem tight_scan {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap + 1 < n) (m : 2≤vs.length)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)<charge vs.length cap (pc vs es)+2) :
    ∃ chosen more,
      let pi := (scan chosen w).map (graphOwn vs cap)
      Order vs (pi ++ more) ∧ pieces es pi+more.length≤pc vs es ∧
      ∀ c, 0≤c → c<n →
        cost n c w ≤ trip (fun i => vec n (slots vs es cap) i c) 0 pi+1 ∧
        vy n c w=0 ∧
        (cost n c w≤3 → Reads n c (fun r => graphBits n vs es cap r c) chosen 0 w) := by
  have short : (w.length : Int)+1<n := by
    have p := Nat.le_trans (pc_le g.points es (order_self g.points)) (pieces_le es vs)
    unfold side at h
    unfold charge at few
    omega
  have h : side vs cap ≤ n := by omega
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
  have feasible := pieces_bound (es:=es) g.points ord
  rw [List.length_map] at feasible
  change pc vs es≤pieces es pi+extra.length at feasible
  have tight : pieces es pi+extra.length≤pc vs es := by omega
  have gap : total n.toNat (fun i => cost n i w) <
      total n.toNat (fun i => trip (fun j => vec n (slots vs es cap) j i) 0 pi)+2 := by
    rw [total_cost pos]
    change (vert w : Int)<travel n (vec n (slots vs es cap)) zeroVec pi+2
    omega
  refine ⟨chosen,extra.map (graphOwn vs cap),ord,?_,?_⟩
  · rw [List.length_map]; exact tight
  intro i a b
  exact ⟨one_slack per gap a (by omega),zero i,
    fun le => read_at nn' lay legal.row sol net zero sel.picked le⟩

#print axioms tight_scan
end LoopLock.Compare

namespace LoopLock.Compare
open LoopLock.Sharp Step

theorem near_private {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap+1<n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)<charge vs.length cap (pc vs es)+2) :
    ∃ chosen more,
      let pi := (scan chosen w).map (graphOwn vs cap)
      let c := privateCol (slots vs es cap) u
      let x := fun r => graphBits n vs es cap r c
      Order vs (pi++more) ∧ pieces es pi+more.length≤pc vs es ∧
      cost n c w ≤ trip x 0 (scan chosen w)+1 ∧
      vy n c w=0 ∧ Reads n c x chosen 0 w := by
  obtain ⟨chosen,more,ord,p,t⟩ := tight_scan g h m legal done few
  have sn := columns_fit g (n:=n) (by omega)
  have v := private_valid sn a
  obtain ⟨le,net,r⟩ := t _ v.1 v.2
  have tr := private_trip sn a (distinct_cat.mp ord.diff).1
  have cheap : cost n (privateCol (slots vs es cap) u) w≤3 := by omega
  rw [←trip_map] at le
  exact ⟨chosen,more,ord,p,le,net,r cheap⟩

theorem final_private {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    {rest : Word} {d : Bool}
    (g : Graph vs es cap) (h : side vs cap+1<n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)<charge vs.length cap (pc vs es)+2)
    (last : w=rest++[V (privateCol (slots vs es cap) u) d]) :
    GoodFirst vs es u := by
  obtain ⟨chosen,more,ord,p,le,net,rd⟩ := near_private g h m a legal done few
  have len : 0<(scan chosen w).length := by
    by_cases e : scan chosen w=[]
    · rw [e,trip,show norm 0=0 by decide] at le
      subst w
      have t := terminal_cost net
      omega
    · cases t : scan chosen w with
      | nil => exact False.elim (e t)
      | cons _ _ => exact Nat.succ_pos _
  obtain ⟨rs,r,t⟩ := ends len
  have eq : graphOwn vs cap r=u := by
    by_cases neq : graphOwn vs cap r=u
    · exact neq
    · have z : graphBits n vs es cap r (privateCol (slots vs es cap) u)=0 := by
        rw [graphBits,private_value (columns_fit g (n:=n) (by omega)) a,if_neg neq]
      subst w
      have b := last_cost rd net t z
      rw [t] at le; omega
  exact cheap_bridge g.points ord p (xs':=rs.map (graphOwn vs cap))
    (by rw [t,List.map_append,List.map_cons,List.map_nil,eq])

theorem leading_private {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    {rest : Word} {d : Bool}
    (g : Graph vs es cap) (h : side vs cap+1<n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap)
    (legal : Legal n (V (privateCol (slots vs es cap) u) d::rest))
    (sol : Solves n (graphBoard n vs es cap) (V (privateCol (slots vs es cap) u) d::rest))
    (few : ((V (privateCol (slots vs es cap) u) d::rest).length : Int)<
      charge vs.length cap (pc vs es)+2) : GoodFirst vs es u := by
  exact final_private g h m a legal.undo_legal (sol.reach (graph_perm g (by omega)))
    (by rw [undo_len]; exact few) (rest:=undo rest) (d:=!d) rfl

#print axioms leading_private
end LoopLock.Compare
