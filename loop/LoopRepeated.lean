-- 扫描全部横步，压缩相邻同点后必恰好得到一次最优点序。
import LoopCompress
namespace LoopLock.Normal
open LoopLock.Sharp Step
variable {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}

def sequence (vs : List Int) (cap : Nat) (w : Word) :=
  (scan (graphRows vs cap) w).map (graphOwn vs cap)

def orderOf (vs : List Int) (cap : Nat) (w : Word) := squash (sequence vs cap w)

theorem cover_bundle {own : Int → Int} {rows : List Int} (b : Bundle cap own vs rows)
    (pos : 0<cap) (u : Int) (m : u ∈ vs) : ∃ r, r ∈ rows ∧ own r=u := by
  induction b with
  | nil => simp at m
  | @cons v vs chunk tail h f _e ih =>
    rcases List.mem_cons.mp m with eq|mt
    · subst v
      have t : 0<chunk.length := by omega
      cases chunk with
      | nil => simp at t
      | cons i xs =>
        have a := List.mem_cons_self i xs
        exact ⟨i,mem_cat.mpr (Or.inl a),f i a⟩
    · obtain ⟨r,hr,id⟩ := ih mt
      exact ⟨r,mem_cat.mpr (Or.inr hr),id⟩

theorem CleanOpt.members (t : CleanOpt n vs es cap w) (g : Graph vs es cap)
    (h : side vs cap≤n) (leg : Legal n w) (i : Int) : i ∈ sequence vs cap w ↔ i ∈ vs := by
  have b := actual_bundle 0 cap vs
  constructor
  · intro m
    obtain ⟨r,hr,e⟩ := List.mem_map.mp m
    subst i
    exact b.mem _ (scan_mem.mp hr).1
  · intro m
    obtain ⟨r,hr,e⟩ := cover_bundle b (Nat.lt_of_lt_of_le (by decide) g.cap_ge) i m
    have one := t.one h leg hr
    exact List.mem_map.mpr ⟨r,scan_mem.mpr ⟨hr,occ_positive.mp (by omega)⟩,e⟩

theorem CleanOpt.read_all (t : CleanOpt n vs es cap w) (h : side vs cap≤n)
    (hn : 2≤n) (leg : Legal n w) (sol : Reaches n (graphBoard n vs es cap) w)
    {c : Int} (hc : 0≤c ∧ c<n) :
    Reads n c (fun r => graphBits n vs es cap r c) (graphRows vs cap) 0 w := by
  intro a r b e m
  rw [Int.zero_add]
  exact t.read h hn leg sol m hc e

theorem CleanOpt.travels (t : CleanOpt n vs es cap w) (h : side vs cap≤n)
    (hn : 2≤n) (leg : Legal n w) (sol : Reaches n (graphBoard n vs es cap) w)
    {c : Int} (hc : 0≤c ∧ c<n) :
    trip (fun u => vec n (slots vs es cap) u c) 0 (sequence vs cap w)≤cost n c w := by
  rw [sequence,←trip_map]
  exact trip_cheap (t.read_all h hn leg sol hc) (by rw [t.zero,Int.zero_add])

theorem CleanOpt.ordered (t : CleanOpt n vs es cap w) (g : Graph vs es cap)
    (pr : Private vs es cap) (h : side vs cap≤n) (hn : 2≤n) (leg : Legal n w)
    (sol : Reaches n (graphBoard n vs es cap) w) :
    Order vs (orderOf vs cap w) := by
  have v := t.members g h leg
  refine ⟨squash_distinct ?_,fun i => squash_mem.trans (v i)⟩
  intro u m
  have sn := columns_fit g h
  have a := pr u ((v u).mp m)
  have c := private_valid sn a
  have e : (fun j => vec n (slots vs es cap) j (privateCol (slots vs es cap) u))=tagBit u :=
    funext (private_value sn a)
  have z := t.travels h hn leg sol c
  obtain ⟨pi,o,_,eq⟩ := t.order
  rw [eq _ c.1 c.2,e] at z
  have low := private_trip sn a o.diff
  rw [e] at low
  exact Int.le_trans z low

structure Itinerary (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (w : Word) : Prop where
  ordered : Order vs (orderOf vs cap w)
  optimal : pieces es (orderOf vs cap w)=pc vs es
  paid : ∀ c, 0≤c → c<n → cost n c w=
    trip (fun r => graphBits n vs es cap r c) 0 (scan (graphRows vs cap) w)

theorem CleanOpt.itinerary (t : CleanOpt n vs es cap w) (g : Graph vs es cap)
    (pr : Private vs es cap) (h : side vs cap≤n) (hn : 2≤n) (leg : Legal n w)
    (sol : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)=charge vs.length cap (pc vs es)) :
    Itinerary n vs es cap w := by
  have ord := t.ordered g pr h hn leg sol
  have budget' := budget (n:=n) (by omega) (marks_diff _ _)
    (graph_layout (es:=es) h).canonical leg.row t.net
  rw [t.noLeft,List.length_nil] at budget'
  have a := order_cost g (columns_fit g h) ord
  have natn := Int.toNat_of_nonneg (show 0≤n by omega)
  let pi := orderOf vs cap w
  let ss := slots vs es cap
  let y := fun c => trip (fun j => vec n ss j c) 0 pi
  have per : ∀ c, 0≤c → c<(n.toNat : Int) → y c≤cost n c w := by
    intro c l z
    dsimp only [y,pi,orderOf]
    rw [squash_trip]
    exact t.travels h hn leg sol ⟨l,by omega⟩
  have le := total_le per
  rw [total_cost (by omega)] at le
  change total n.toNat y≤(vert w:Int) at le
  have low := pc_le g.points es ord
  change _+total n.toNat y=charge _ _ _ at a
  unfold charge at a few
  have eq : total n.toNat (fun c => cost n c w)=total n.toNat y := by
    rw [total_cost (by omega)]
    omega
  refine ⟨ord,by omega,?_⟩
  intro c l u
  have v := coordinate_equal per eq (i:=c) l (by omega)
  dsimp only [y,pi,orderOf,sequence,ss] at v
  rw [squash_trip,←trip_map] at v
  exact v

#print axioms CleanOpt.ordered
#print axioms CleanOpt.itinerary
end LoopLock.Normal
