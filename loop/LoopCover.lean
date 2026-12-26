-- 路径覆盖采用列表族的原定义，平展后恰为顶点的一次枚举，因此路径均简单且互不相交。
import LoopTour
namespace LoopLock

def concatenate : List (List Int) → List Int
  | [] => []
  | xs::ps => xs ++ concatenate ps

def allPaths (es : List Slot) : List (List Int) → Prop
  | [] => True
  | xs::ps => path es xs ∧ allPaths es ps

structure Cover (vs : List Int) (es : List Slot) (ps : List (List Int)) : Prop where
  enumeration : Order vs (concatenate ps)
  paths : allPaths es ps

theorem breaks_chain {es : List Slot} {u : Int} {xs : List Int} (c : chain es u xs)
    (ys : List Int) : breaksFrom es u (xs++ys) ≤ pieces es ys := by
  induction xs generalizing u with
  | nil =>
    cases ys with
    | nil => exact Nat.le_refl _
    | cons v vs =>
      have e := gap_le es u v
      simp only [List.nil_append,breaksFrom,pieces]
      omega
  | cons v vs ih =>
    rw [List.cons_append,breaksFrom,gap,if_pos c.1,Nat.zero_add]
    exact ih c.2

theorem join_paths {es : List Slot} {ps : List (List Int)} (h : allPaths es ps) :
    pieces es (concatenate ps) ≤ ps.length := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons xs ps ih =>
    cases xs with
    | nil => exact False.elim h.1
    | cons u us =>
      have e := breaks_chain (es:=es) (u:=u) (xs:=us) h.1 (concatenate ps)
      have t := ih h.2
      simp only [concatenate,List.cons_append,pieces,List.length_cons]
      omega

theorem split_head (es : List Slot) (u : Int) (us : List Int) :
    ∃ a ps, a ++ concatenate ps = us ∧ chain es u a ∧ allPaths es ps ∧
      ps.length = breaksFrom es u us := by
  induction us generalizing u with
  | nil => exact ⟨[],[],rfl,True.intro,True.intro,rfl⟩
  | cons v vs ih =>
    obtain ⟨a,ps,m,c,h,e⟩ := ih v
    by_cases adj : adjacent es u v
    · refine ⟨v::a,ps,?_,⟨adj,c⟩,h,?_⟩
      · rw [List.cons_append,m]
      · rw [breaksFrom,gap,if_pos adj,Nat.zero_add,e]
    · refine ⟨[],(v::a)::ps,?_,True.intro,⟨c,h⟩,?_⟩
      · rw [List.nil_append,concatenate,List.cons_append,m]
      · rw [breaksFrom,gap,if_neg adj,List.length_cons,e]; omega

theorem split_paths (es : List Slot) (pi : List Int) :
    ∃ ps, concatenate ps = pi ∧ allPaths es ps ∧ ps.length = pieces es pi := by
  cases pi with
  | nil => exact ⟨[],rfl,True.intro,rfl⟩
  | cons u us =>
    obtain ⟨a,ps,m,c,h,e⟩ := split_head es u us
    refine ⟨(u::a)::ps,?_,⟨c,h⟩,?_⟩
    · rw [concatenate,List.cons_append,m]
    · simp only [List.length_cons,pieces,e]; omega

theorem Order.cover {vs pi : List Int} (ord : Order vs pi) (es : List Slot) :
    ∃ ps, Cover vs es ps ∧ ps.length=pieces es pi := by
  obtain ⟨ps,e,h,l⟩ := split_paths es pi
  exact ⟨ps,⟨e.symm ▸ ord,h⟩,l⟩

-- 只为定义最优值使用自然数良序性；编码和步字程序无需选择公理。
theorem exists_least {p : Nat → Prop} (ex : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → i ≤ j := by
  obtain ⟨i,hi⟩ := ex
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    by_cases better : ∃ j, j<i ∧ p j
    · obtain ⟨j,m,h⟩ := better
      exact ih j m h
    · exact ⟨i,hi,fun j hj => by
        by_cases b : j<i
        · exact False.elim (better ⟨j,b,hj⟩)
        · omega⟩

noncomputable def least (p : Nat → Prop) : Nat :=
  open Classical in
  if h : ∃ i, p i then Classical.choose (exists_least h) else 0

theorem least_spec {p : Nat → Prop} (h : ∃ i, p i) :
    p (least p) ∧ ∀ j, p j → least p ≤ j := by
  rw [least,dif_pos h]
  exact Classical.choose_spec (exists_least h)

def CoverSize (vs : List Int) (es : List Slot) (k : Nat) : Prop :=
  ∃ ps, Cover vs es ps ∧ ps.length=k

noncomputable def pc (vs : List Int) (es : List Slot) : Nat := least (CoverSize vs es)

theorem pc_spec {vs : List Int} (d : distinct vs) (es : List Slot) :
    CoverSize vs es (pc vs es) ∧ ∀ k, CoverSize vs es k → pc vs es ≤ k :=
  least_spec ⟨pieces es vs,Order.cover ⟨d,fun _ => Iff.rfl⟩ es⟩

theorem pc_le {vs pi : List Int} (d : distinct vs) (es : List Slot) (ord : Order vs pi) :
    pc vs es ≤ pieces es pi := (pc_spec d es).2 _ (ord.cover es)

theorem pc_order {vs : List Int} (d : distinct vs) (es : List Slot) :
    ∃ pi, Order vs pi ∧ pieces es pi=pc vs es := by
  obtain ⟨ps,h,e⟩ := (pc_spec d es).1
  have t := join_paths h.paths
  have lo := pc_le d es h.enumeration
  exact ⟨_,h.enumeration,by omega⟩

theorem pc_hamilton {vs : List Int} {es : List Slot} (d : distinct vs) (hm : 0 < vs.length) :
    pc vs es=1 ↔ Hamiltonian vs es := by
  obtain ⟨pi,ord,e⟩ := pc_order d es
  constructor
  · intro h
    exact ⟨pi,ord,(pieces_one es pi).mp (e.trans h)⟩
  · rintro ⟨xs,h,c⟩
    have t := pc_le d es h
    rw [(pieces_one _ _).mpr c] at t
    have p := pieces_pos (pi:=pi) (by rw [ord.len d]; exact hm) es
    omega

#print axioms pc_order
#print axioms pc_hamilton
end LoopLock
