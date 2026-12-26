-- 从逐步解字计算点序，无判定预言机，无经典选择。
import LoopDistance
namespace LoopLock
open Step

def clearAt (n r : Int) : Step → Bool
  | H i false => decide ((r + -1)%n ≠ i%n ∧ r%n ≠ i%n ∧ (r+1)%n ≠ i%n)
  | _ => true

def isClean (n r : Int) (w : Word) : Bool := w.all (clearAt n r)

theorem clean_spec (n r : Int) (w : Word) : isClean n r w = true ↔ clean n r 1 w := by
  rw [isClean,List.all_eq_true]
  constructor
  · intro h i hi e l u
    have p := h _ hi
    simp only [clearAt,decide_eq_true_eq] at p
    have z : e = -1 ∨ e=0 ∨ e=1 := by omega
    rcases z with a|a|a
    · rw [a]; exact p.1
    · rw [a,Int.add_zero]; exact p.2.1
    · rw [a]; exact p.2.2
  · intro h s m
    cases s with
    | V => rfl
    | H i d =>
      cases d with
      | true => rfl
      | false =>
        have f := h i m
        simp only [clearAt,decide_eq_true_eq]
        have z := f 0 (by decide) (by decide)
        rw [Int.add_zero] at z
        exact ⟨f (-1) (by decide) (by decide),z,f 1 (by decide) (by decide)⟩

structure PickResult where
  chosen : List Int
  extra : List Int
  bad : List Int

def select (good : Int → Bool) (b cap : Nat) : List Int → PickResult
  | [] => ⟨[],[],[]⟩
  | _::vs =>
    let rest := select good (b+cap) cap vs
    match (marks b cap).filter good with
    | [] => ⟨rest.chosen,3*(b : Int)::rest.extra,marks b cap++rest.bad⟩
    | r::_ => ⟨r::rest.chosen,rest.extra,rest.bad⟩


theorem select_spec {cap : Nat} (good : Int → Bool) (test : Int → Prop)
    (yes : ∀ r, good r = true ↔ test r)
    (pos : 0 < cap) {vs : List Int} (dp : distinct vs) {b : Nat}
    {own : Int → Int} (eq : ∀ r, r ∈ marks b (vs.length*cap) → own r=owners b cap vs r) :
    let p := select good b cap vs
    Picks cap own test vs (marks b (vs.length*cap)) p.chosen p.extra p.bad := by
  induction vs generalizing b with
  | nil =>
    refine ⟨by simp [select],by simp [select],by simp [select],True.intro,by simp [select],
      True.intro,?_⟩
    intro i; simp [select]
  | cons v vs ih =>
    have cut : marks b ((v::vs).length*cap) = marks b cap ++ marks (b+cap) (vs.length*cap) := by
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,marks_split]
    rw [cut] at eq ⊢
    have splitd := distinct_cat.mp (show distinct (marks b cap ++ marks (b+cap) (vs.length*cap))
      by rw [←cut]; exact marks_diff _ _)
    have into : ∀ r, r ∈ marks (b+cap) (vs.length*cap) →
        r ∈ marks b cap ++ marks (b+cap) (vs.length*cap) :=
      fun _ hr => mem_cat.mpr (Or.inr hr)
    have tail : ∀ r, r ∈ marks (b+cap) (vs.length*cap) → own r=owners (b+cap) cap vs r := by
      intro r m
      have ne : r ∉ marks b cap := fun h => splitd.2.2 r h m
      rw [eq _ (into _ m)]
      simp [owners,ne]
    have fix : ∀ r, r ∈ marks b cap → own r=v := by
      intro r m
      rw [eq _ (mem_cat.mpr (Or.inl m))]
      simp [owners,m]
    have h := ih dp.2 tail
    rw [select]
    cases found : (marks b cap).filter good with
    | cons r rest =>
      have z := List.mem_filter.mp (show r ∈ (marks b cap).filter good by
        rw [found]; exact List.mem_cons_self _ _)
      refine ⟨?_,fun i m => into _ (h.omitted i m),?_,h.diff,h.count,?_⟩
      · intro i m
        rcases List.mem_cons.mp m with e|m
        · subst i; exact ⟨mem_cat.mpr (Or.inl z.1),(yes _).mp z.2⟩
        · exact ⟨into _ (h.free _ m).1,(h.free _ m).2⟩
      · intro i m
        exact ⟨into _ (h.charged _ m).1,(h.charged _ m).2⟩
      · dsimp only
        rw [List.map_cons,fix _ z.1,List.cons_append]
        exact h.order.front dp.1
    | nil =>
      have m : 3*(b : Int) ∈ marks b cap := marks_mem.mpr ⟨b,by omega,by omega,rfl⟩
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro i hi
        exact ⟨into _ (h.free _ hi).1,(h.free _ hi).2⟩
      · intro i hi
        rcases List.mem_cons.mp hi with e|hc
        · subst i; exact mem_cat.mpr (Or.inl m)
        · exact into _ (h.omitted _ hc)
      · intro i hi
        rcases mem_cat.mp hi with hc|hb
        · refine ⟨mem_cat.mpr (Or.inl hc),?_⟩
          intro hg
          have t := List.mem_filter.mpr (And.intro hc ((yes i).mpr hg))
          rw [found] at t
          simp at t
        · exact ⟨into _ (h.charged _ hb).1,(h.charged _ hb).2⟩
      · exact distinct_cat.mpr ⟨splitd.1,h.diff,
          fun i hi hm => splitd.2.2 i hi (h.charged _ hm).1⟩
      · dsimp only
        rw [List.length_append,marks_size,h.count,List.length_cons,Nat.succ_mul,Nat.add_comm]
      · dsimp only
        rw [List.map_cons,fix _ m]
        exact h.order.middle dp.1

#print axioms select_spec
end LoopLock

namespace LoopLock
-- graphRead 处理从秩序盘出发的字，graphReadSolution 处理给定复原解。
def graphRead (n : Int) (vs : List Int) (cap : Nat) (w : Word) : List Int :=
  if 3*((vs.length*cap : Nat) : Int) ≤ (w.length : Int) then vs else
  let p := select (fun r => isClean n r w) 0 cap vs
  (scan p.chosen w ++ p.extra).map (graphOwn vs cap)

def graphReadSolution (n : Int) (vs : List Int) (cap : Nat) (w : Word) : List Int :=
  graphRead n vs cap (undo w)

theorem graphRead_spec {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n)
    (valid : Legal n w) (done : Reaches n (graphBoard n vs es cap) w) :
    let pi := graphRead n vs cap w
    Order vs pi ∧ charge vs.length cap (pieces es pi) ≤ (w.length : Int) := by
  by_cases long : 3*((vs.length*cap : Nat) : Int) ≤ (w.length : Int)
  · rw [graphRead,if_pos long]
    refine ⟨order_self g.points,?_⟩
    have b := pieces_le es vs
    dsimp only [charge]; omega
  · have nn := (side_size h).2
    have sn := columns_fit g h
    have sz : (indices (slots vs es cap).length).length ≤ (graphRows vs cap).length := by
      have e := slots_size g
      rw [indices_len,graphRows,marks_size]; omega
    have c := g.cap_ge
    have pick := select_spec (b:=0) (own:=owners 0 cap vs) (fun r => isClean n r w)
       (fun r => clean n r 1 w) (fun r => clean_spec n r w) (by omega) g.points (fun _ _ => rfl)
    have res := decode (by omega) (by omega) sz (graph_layout h) (marks_diff _ _)
      valid.row ((graph_reaches h).mp done) (pick.selection g sn)
    have ord := pick.rescan res.1 res.2.1
    rw [graphRead,if_neg long]
    refine ⟨ord,?_⟩
    have bound := res.2.2
    unfold graphBits graphOwn graphRows at bound
    rw [tour_map,order_cost g sn ord] at bound
    exact bound

theorem graphReadSolution_spec {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n)
    (valid : Legal n w) (done : Solves n (graphBoard n vs es cap) w) :
    let pi := graphReadSolution n vs cap w
    Order vs pi ∧ charge vs.length cap (pieces es pi) ≤ (w.length : Int) := by
  have dec := graphRead_spec g h valid.undo_legal (done.reach (graph_perm g h))
  rw [undo_len] at dec
  exact dec

#print axioms graphReadSolution_spec
end LoopLock
