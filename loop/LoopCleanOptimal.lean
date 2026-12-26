-- 私有列上的不可省费用使所有最短字的每条标记行恰被右移一次。
import LoopSlack
namespace LoopLock.Normal
open LoopLock.Sharp LoopLock.Compare Step

theorem coordinate_equal {k : Nat} {f g : Int → Int}
    (all : ∀ c, 0≤c → c<(k : Int) → f c ≤ g c)
    (eq : total k g=total k f) {i : Int} (lo : 0≤i) (hi : i<(k : Int)) :
    g i=f i := by
  have z := all _ lo hi
  by_cases e : g i=f i
  · exact e
  · have t : total k (fun c => f c+indicator i c) ≤ total k g := by
      apply total_le
      intro c a b
      by_cases id : c=i
      · subst c; simp [indicator]; omega
      · simpa [indicator,id] using all c a b
    rw [total_add,total_indicator lo hi] at t
    change total k f+1≤total k g at t
    omega

theorem missed_zero {n u : Int} {ss : List Slot} {pi : List Int}
    (ge : (ss.length : Int)≤n) (m : (u,u) ∈ ss) (missing : u ∉ pi) :
    trip (fun i => vec n ss i (privateCol ss u)) 0 pi=0 := by
  induction pi with
  | nil => rfl
  | cons i pi ih =>
    have ne : i≠u := fun e => missing (List.mem_cons.mpr (Or.inl e.symm))
    rw [trip,private_value ge m,if_neg ne,ih
      (fun h => missing (List.mem_cons.mpr (Or.inr h)))]
    rfl

def Private (vs : List Int) (es : List Slot) (cap : Nat) : Prop :=
  ∀ u, u ∈ vs → (u,u) ∈ slots vs es cap

structure CleanOpt (n : Int) (vs : List Int) (es : List Slot) (cap : Nat)
    (w : Word) : Prop where
  net : Net n (graphRows vs cap) w
  zero : ∀ j, vy n j w=0
  noLeft : leftRows w=[]
  costs : ∀ i, 0≤i → i<n → cost n i w≤4
  order : ∃ pi, Order vs pi ∧ pieces es pi=pc vs es ∧
    ∀ i, 0≤i → i<n → cost n i w=trip (fun j => vec n (slots vs es cap) j i) 0 pi

theorem clean_optimal {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (pr : Private vs es cap)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (short : (w.length : Int)<n)
    (few : (w.length : Int)=charge vs.length cap (pc vs es)) :
    CleanOpt n vs es cap w := by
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
  have many : 2≤(graphRows vs cap).length := by
    rw [graphRows,marks_size]
    have := Nat.mul_le_mul m g.cap_ge
    omega
  have net := wide_net short (by omega) many sz lay (marks_diff _ _) sol
  have once : ∀ r, r ∈ chosen → occ r true w = 1 := by
    intro r hr
    have e := sel.picked r hr
    exact occurs_once lay legal.row net e.1 e.2
  have nodup := scan_distinct (chosen:=chosen) (w:=w)
    (fun r hr => by rw [once r hr]; omega)
  have scanned : ∀ r, r ∈ scan chosen w ↔ r ∈ chosen := by
    intro r
    constructor
    · exact fun r' => (scan_mem.mp r').1
    · intro hr
      exact scan_mem.mpr ⟨hr,occ_positive.mp (by rw [once r hr]; omega)⟩
  have ord := pick.rescan nodup scanned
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
    · have le := mass_subset (fun r => graphBits n vs es cap r i) nodup
        (fun r hr => (scanned r).mp hr)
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
  have exact : total n.toNat (fun i => cost n i w) =
      total n.toNat (fun i => trip (fun j => vec n (slots vs es cap) j i) 0 pi) := by
    rw [total_cost pos]
    change (vert w : Int)=travel n (vec n (slots vs es cap)) zeroVec pi
    omega
  have equality : ∀ i, 0≤i → i<n →
      cost n i w=trip (fun j => vec n (slots vs es cap) j i) 0 pi :=
    fun i a b => coordinate_equal per exact a (by omega)
  have paid : bad.length=(leftRows w).length := by omega
  have missing : extra=[] := by
    by_cases e : extra=[]
    · exact e
    · obtain ⟨r,mr⟩ : ∃ r, r ∈ extra := by
        cases extra with
        | nil => contradiction
        | cons _ _ => exact ⟨_,List.mem_cons_self _ _⟩
      let u := graphOwn vs cap r
      let ss := slots vs es cap
      let j := privateCol ss u
      have q : u ∈ extra.map (graphOwn vs cap) := List.mem_map.mpr ⟨r,mr,rfl⟩
      have um := (ord.members u).mp (mem_cat.mpr (Or.inr q))
      have off : u ∉ pi := fun k => (distinct_cat.mp ord.diff).2.2 u k q
      have a := pr u um
      have v := private_valid sn a
      have z : graphBits n vs es cap r j=1 := by
        unfold graphBits
        dsimp only [j,ss,u]
        rw [private_value sn a,if_pos rfl]
      have lo := all_active nn' lay legal.row sol net (zero j)
        (pick.omitted _ mr) z sel.diff sel.subset sel.dirty paid
      have eq := equality _ v.1 v.2
      rw [missed_zero sn a off] at eq
      exact False.elim (by change 2≤cost n (privateCol (slots vs es cap) u) w at lo; omega)
  have empty : (leftRows w).length=0 := by rw [missing,List.length_nil,Nat.zero_mul] at szbad; omega
  rw [missing,List.map_nil,List.append_nil] at ord
  rw [missing,List.length_nil] at tight feasible
  refine ⟨net,zero,List.length_eq_zero.mp empty,?_,pi,ord,by omega,equality⟩
  intro i a b
  rw [equality i a b]
  dsimp only [pi]
  rw [←trip_map]
  exact trip_sparse (vec_mass n _ d i)

#print axioms clean_optimal
end LoopLock.Normal
