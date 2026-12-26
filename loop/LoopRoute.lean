-- 给定顶点序，程序显式输出逐行、逐列的单位步字。
import LoopWalk
namespace LoopLock
open Step

def block (rows : List Int) (own : Int → Int) (v : Int) : List Int :=
  rows.filter (fun r => decide (own r = v))

def unroll (rows : List Int) (own : Int → Int) : List Int → List Int
  | [] => []
  | v::vs => block rows own v ++ unroll rows own vs

theorem mem_block {rows : List Int} {own : Int → Int} {v r : Int} :
    r ∈ block rows own v ↔ r ∈ rows ∧ own r=v := by
  simp [block,List.mem_filter]

theorem diff_block {rows : List Int} (h : distinct rows) (own : Int → Int) (v : Int) :
    distinct (block rows own v) := by
  induction rows with
  | nil => exact True.intro
  | cons r rows ih =>
    have d := ih h.2
    unfold block at d ⊢
    rw [List.filter_cons]
    split
    · exact ⟨fun m => h.1 (List.mem_filter.mp m).1,d⟩
    · exact d

theorem mem_unroll {rows vs : List Int} {own : Int → Int} {r : Int} :
    r ∈ unroll rows own vs ↔ r ∈ rows ∧ own r ∈ vs := by
  induction vs with
  | nil => simp [unroll]
  | cons v vs ih =>
    rw [unroll,mem_cat,mem_block,ih,List.mem_cons,and_or_left]

theorem diff_unroll {rows vs : List Int} (dr : distinct rows) (dv : distinct vs)
    (own : Int → Int) : distinct (unroll rows own vs) := by
  induction vs with
  | nil => exact True.intro
  | cons v vs ih =>
    refine distinct_cat.mpr ⟨diff_block dr _ _,ih dv.2,?_⟩
    intro r m h
    exact dv.1 ((mem_block.mp m).2 ▸ (mem_unroll.mp h).2)

theorem unroll_order {rows vs pi : List Int} {own : Int → Int} {cap : Nat}
    (b : Bundle cap own vs rows) (dr : distinct rows) (ord : Order vs pi) :
    Order rows (unroll rows own pi) := by
  refine ⟨diff_unroll dr ord.diff own,?_⟩
  intro r
  rw [mem_unroll,ord.members]
  exact ⟨And.left,fun m => ⟨m,b.mem r m⟩⟩

def pushRows (rs : List Int) : Word := rs.map (fun r => H r true)

theorem push_legal {n : Int} {rs : List Int}
    (valid : ∀ r, r ∈ rs → 0 ≤ r ∧ r<n) : Legal n (pushRows rs) := by
  constructor
  · intro i d h
    obtain ⟨r,m,e⟩ := List.mem_map.mp h
    cases e; exact valid _ m
  · intro j d h
    obtain ⟨_,_,e⟩ := List.mem_map.mp h
    cases e

theorem Plan.prefixH {n : Int} {x : Int → Int → Int} {a : Int → Int}
    {v : Word} {rs rows : List Int} (h : Plan n x a rows v)
    (diff : distinct (rs++rows)) (eq : ∀ r, r ∈ rs → ∀ i, a i=x r i) :
    Plan n x a (rs++rows) (pushRows rs++v) := by
  induction rs with
  | nil => exact h
  | cons r rs ih =>
    exact Plan.horizontal diff.1 (eq _ (List.mem_cons_self _ _))
      (ih diff.2 (fun i hi => eq _ (List.mem_cons.mpr (Or.inr hi))))

def route (n : Int) (rows : List Int) (own : Int → Int) (y : Int → Int → Int)
    (a : Int → Int) : List Int → Word
  | [] => walk a zeroVec n.toNat
  | v::vs => walk a (y v) n.toNat ++
             (pushRows (block rows own v) ++ route n rows own y (y v) vs)

def travel (n : Int) (y : Int → Int → Int) (a : Int → Int) (pi : List Int) : Int :=
  total n.toNat (fun c => trip (fun v => y v c) (a c) pi)

theorem travel_nil (n : Int) (y : Int → Int → Int) (a : Int → Int) :
    travel n y a [] = weight n a := rfl

theorem travel_cons (n : Int) (y : Int → Int → Int) (a : Int → Int)
    (v : Int) (pi : List Int) :
    travel n y a (v::pi)=delta n a (y v)+travel n y (y v) pi := by
  unfold travel delta
  simp only [trip,total_add]

theorem trip_map (own y : Int → Int) (rs : List Int) (a : Int) :
    trip (fun r => y (own r)) a rs = trip y a (rs.map own) := by
  induction rs generalizing a with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,trip,trip,ih]

theorem tour_map (n : Int) (own : Int → Int) (y : Int → Int → Int) (rs : List Int) :
    tour n (fun r => y (own r)) rs = travel n y zeroVec (rs.map own) := by
  apply total_ext
  intro i _ _
  exact trip_map own (fun v => y v i) rs 0

theorem route_cost {n : Int} {rows : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int} (byy : ∀ i, binary (y i))
    (ba : binary a) (pi : List Int) :
    ((route n rows own y a pi).length : Int) =
       ((unroll rows own pi).length : Int)+travel n y a pi := by
  induction pi generalizing a with
  | nil =>
    rw [route,walk_cost ba binary_zero,travel_nil]
    simp [weight,unroll,zeroVec]
  | cons v vs ih =>
    rw [route,unroll,List.length_append,List.length_append,List.length_append,
      pushRows,List.length_map,Int.ofNat_add,Int.ofNat_add,Int.ofNat_add,
      travel_cons,walk_cost ba (byy _),ih (byy _)]
    unfold delta
    omega

theorem route_legal {n : Int} {rows : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int}
    (hn : 0 < n) (valid : ∀ r, r ∈ rows → 0 ≤ r ∧ r<n) (pi : List Int) :
    Legal n (route n rows own y a pi) := by
  have tn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  induction pi generalizing a with
  | nil => exact walk_legal (by omega) _ _
  | cons v vs ih =>
    exact (walk_legal (by omega) _ _).append
      ((push_legal (fun r h => valid _ (mem_block.mp h).1)).append ih)

theorem route_plan {n : Int} {rows pi : List Int} {own : Int → Int}
    {y : Int → Int → Int} {a : Int → Int}
    (hn : 0 < n) (byy : ∀ i, binary (y i)) (py : ∀ i, periodic n (y i))
    (ba : binary a) (pa : periodic n a) (du : distinct (unroll rows own pi)) :
    Plan n (fun r => y (own r)) a (unroll rows own pi) (route n rows own y a pi) := by
  induction pi generalizing a with
  | nil =>
    have p : Plan n (fun r => y (own r)) zeroVec [] [] := .stop (fun _ => rfl)
    have e := p.prefixWalk hn ba binary_zero pa (period_zero n)
    rw [List.append_nil] at e
    exact e
  | cons v vs ih =>
    rw [unroll] at du
    have tail := ih (byy v) (py v) (distinct_cat.mp du).2.1
    have h := tail.prefixH du (fun r m i => by rw [(mem_block.mp m).2])
    exact h.prefixWalk hn ba (byy v) pa (py v)

theorem Layout.reorder {n t : Int} {rows xs cols : List Int} {x : Int → Int → Int}
    (h : Layout n t rows cols x) (ord : Order rows xs) : Layout n t xs cols x := by
  exact ⟨h.positive,fun r hr => h.canonical _ ((ord.members _).mp hr),
    fun r hr => h.bits _ ((ord.members _).mp hr),
    fun r hr => h.support _ ((ord.members _).mp hr),
    fun r s hr hs => h.sep _ _ ((ord.members _).mp hr) ((ord.members _).mp hs)⟩

theorem Realizes.reorder {n : Int} {rows xs : List Int} {x : Int → Int → Int} {w : Word}
    (h : Realizes n xs x w) (ord : Order rows xs) : Realizes n rows x w := by
  exact ⟨fun r hr => h.ring _ ((ord.members _).mpr hr),
    fun p c outside => h.fixed p c (fun r hr => outside _ ((ord.members _).mp hr))⟩

theorem build_route {n t : Int} {rows cols vs pi : List Int} {cap : Nat} {own : Int → Int}
    {y : Int → Int → Int} (hn : 0 < n)
    (byy : ∀ i, binary (y i)) (py : ∀ i, periodic n (y i))
    (b : Bundle cap own vs rows) (dr : distinct rows) (ord : Order vs pi)
    (lay : Layout n t rows cols (fun r => y (own r))) :
    let w := route n rows own y zeroVec pi
    Legal n w ∧ Realizes n rows (fun r => y (own r)) w ∧
    (w.length : Int) = (rows.length : Int)+travel n y zeroVec pi := by
  have u := unroll_order b dr ord
  have plan := route_plan hn byy py binary_zero (period_zero n) u.diff
  have solved := realize_plan (lay.reorder u) plan
  refine ⟨route_legal hn lay.canonical pi,solved.reorder u,?_⟩
  rw [route_cost byy binary_zero,u.len dr]

#print axioms build_route
#print axioms tour_map
end LoopLock
