-- 从有限标签上的无向邻接表生成无重复整数边表。适用于任意标签。
import LoopBasic
namespace LoopLock.Network
open LoopLock

variable {α : Type}

def uniq : List α → Prop
  | [] => True
  | x::xs => x ∉ xs ∧ uniq xs

theorem uniq_cat {xs ys : List α} :
    uniq (xs++ys) ↔ uniq xs ∧ uniq ys ∧ (∀ i, i ∈ xs → i ∉ ys) := by
  induction xs with
  | nil => simp [uniq]
  | cons i xs ih =>
    rw [List.cons_append,uniq,uniq,ih]
    constructor
    · rintro ⟨h,a,b,d⟩
      refine ⟨⟨fun m => h (mem_cat.mpr (Or.inl m)),a⟩,b,?_⟩
      intro j m
      rcases List.mem_cons.mp m with e|e
      · subst j; exact fun t => h (mem_cat.mpr (Or.inr t))
      · exact d j e
    · rintro ⟨⟨h,a⟩,b,d⟩
      exact ⟨fun m => (mem_cat.mp m).elim h (d _ (List.mem_cons_self _ _)),a,b,
        fun j e => d _ (List.mem_cons.mpr (Or.inr e))⟩

theorem mem_rev {xs : List α} {x : α} : x ∈ xs.reverse ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.reverse_cons,mem_cat,ih]; simp [or_comm]

theorem uniq_rev {xs : List α} (d : uniq xs) : uniq xs.reverse := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih =>
    rw [List.reverse_cons]
    apply uniq_cat.mpr
    refine ⟨ih d.2,by simp [uniq],?_⟩
    intro j m t
    have e : j=i := by simpa using t
    subst j
    exact d.1 (mem_rev.mp m)

structure Enumeration (S : α → Prop) (xs : List α) : Prop where
  diff : uniq xs
  mem : ∀ x, x ∈ xs ↔ S x

-- 编号函数在域内取唯一的非负整数。
def index [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y::ys => if x=y then 0 else index x ys + 1

def code [DecidableEq α] (xs : List α) (x : α) : Int := (index x xs : Int)

theorem index_lt [DecidableEq α] {xs : List α} {x : α} (h : x ∈ xs) :
    index x xs < xs.length := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [index,List.length_cons]
    split
    · omega
    · next ne => exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left ne))

theorem at_index [DecidableEq α] {xs : List α} {x : α} (h : x ∈ xs) :
    xs.get? (index x xs) = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [index]
    split
    · next e => subst y; rfl
    · next ne => exact ih ((List.mem_cons.mp h).resolve_left ne)

theorem index_at [DecidableEq α] {xs : List α} {x : α} {i : Nat}
    (d : uniq xs) (e : xs.get? i = some x) : x ∈ xs ∧ index x xs=i := by
  induction xs generalizing i with
  | nil => cases i <;> cases e
  | cons y ys ih =>
    cases i with
    | zero =>
      change some y = some x at e
      cases e
      simp [index]
    | succ i =>
      obtain ⟨m,h⟩ := ih d.2 (i:=i) e
      have ne : x ≠ y := fun he => d.1 (he ▸ m)
      exact ⟨List.mem_cons.mpr (Or.inr m),by rw [index,if_neg ne,h]⟩

theorem code_inj [DecidableEq α] {xs : List α} {x y : α}
    (hx : x ∈ xs) (hy : y ∈ xs) (e : code xs x=code xs y) : x=y := by
  unfold code at e
  have t := at_index hx
  rw [show index x xs=index y xs by omega,at_index hy] at t
  exact Option.some.inj t.symm

theorem code_diff [DecidableEq α] {xs ys : List α} (h : uniq ys)
    (sub : ∀ i, i ∈ ys → i ∈ xs) : distinct (ys.map (code xs)) := by
  induction ys with
  | nil => exact True.intro
  | cons y ys ih =>
    have inc : ∀ i, i ∈ ys → i ∈ xs := fun i m => sub i (List.mem_cons.mpr (Or.inr m))
    rw [List.map_cons,distinct]
    refine ⟨?_,ih h.2 inc⟩
    intro t
    obtain ⟨i,m,e⟩ := List.mem_map.mp t
    have eq := code_inj (inc _ m) (sub _ (List.mem_cons_self _ _)) e
    exact h.1 (eq ▸ m)

theorem code_order [DecidableEq α] {xs ys : List α} {S : α → Prop}
    (a : Enumeration S xs) (b : Enumeration S ys) :
    Order (xs.map (code xs)) (ys.map (code xs)) := by
  refine ⟨code_diff b.diff (fun i m => (a.mem i).mpr ((b.mem i).mp m)),?_⟩
  intro i
  simp only [List.mem_map,a.mem,b.mem]

def incident (x : Int) : List Slot → List Int
  | [] => []
  | (u,v)::es =>
    if u=x then v::incident x es
    else if v=x then u::incident x es
    else incident x es

theorem incident_iff (x y : Int) (es : List Slot) :
    y ∈ incident x es ↔ adjacent es x y := by
  induction es with
  | nil => simp [incident,adjacent]
  | cons s es ih =>
    obtain ⟨u,v⟩ := s
    have head : adjacent ((u,v)::es) x y ↔
        (x=u ∧ y=v) ∨ (y=u ∧ x=v) ∨ adjacent es x y := by
      simp only [adjacent,List.mem_cons,Prod.mk.injEq]
      rw [or_assoc]
      exact or_congr Iff.rfl or_left_comm
    rw [head,incident]
    by_cases e : u=x
    · subst u
      by_cases m : v=x
      · subst v; simp [ih]
      · simp [ih,Ne.symm m]
    · by_cases m : v=x
      · subst v; simp [e,Ne.symm e,ih]
      · simp [e,m,Ne.symm e,Ne.symm m,ih]

theorem incident_diff (x : Int) {es : List Slot} (d : noRepeat es) :
    distinct (incident x es) := by
  induction es with
  | nil => exact True.intro
  | cons s es ih =>
    obtain ⟨u,v⟩ := s
    rw [incident]
    split
    · next e =>
      subst u
      exact ⟨fun m => d.1 ((incident_iff _ _ _).mp m),ih d.2⟩
    · split
      · next e =>
        subst v
        refine ⟨?_,ih d.2⟩
        intro m
        have h := (incident_iff _ _ _).mp m
        exact d.1 (Or.symm h)
      · exact ih d.2

theorem incident_size (x : Int) (es : List Slot) :
    degree es x = ((incident x es).length : Int) := by
  unfold degree
  induction es with
  | nil => rfl
  | cons s es ih =>
    obtain ⟨u,v⟩ := s
    by_cases e : u=x
    · subst u; simp [incident,bit,isum,ih,Int.add_comm]
    · by_cases m : v=x
      · subst v; simp [incident,bit,isum,ih,e,Int.add_comm]
      · simp [incident,bit,isum,ih,e,m,Ne.symm e,Ne.symm m]
end LoopLock.Network

namespace LoopLock.Network
open LoopLock
variable {α : Type}

def pathsFrom (f : α → Int) (edge : α → α → Bool) (xs : List α) (x : α) : List Slot :=
  (xs.filter (edge x)).map (fun y => (f x,f y))

def pairs (f : α → Int) (edge : α → α → Bool) (xs : List α) : List α → List Slot
  | [] => []
  | x::ys => pathsFrom f edge xs x ++ pairs f edge xs ys

theorem mem_pairs {f : α → Int} {edge : α → α → Bool} {xs ys : List α} {s : Slot} :
    s ∈ pairs f edge xs ys ↔
      ∃ x y, x ∈ ys ∧ y ∈ xs ∧ edge x y = true ∧ (f x,f y)=s := by
  induction ys with
  | nil => simp [pairs]
  | cons i ys ih =>
    rw [pairs,mem_cat,pathsFrom,List.mem_map,ih]
    constructor
    · rintro (⟨y,m,e⟩|⟨x,y,m,h,t,e⟩)
      · have b := List.mem_filter.mp m
        exact ⟨i,y,List.mem_cons_self _ _,b.1,b.2,e⟩
      · exact ⟨x,y,List.mem_cons.mpr (Or.inr m),h,t,e⟩
    · rintro ⟨x,y,m,h,t,e⟩
      rcases List.mem_cons.mp m with eq|rest
      · subst i; exact Or.inl ⟨y,List.mem_filter.mpr ⟨h,t⟩,e⟩
      · exact Or.inr ⟨x,y,rest,h,t,e⟩

-- 简化有向候选边表，删自环及方向无关的重复边。
def prune : List Slot → List Slot
  | [] => []
  | s::es =>
    let t := prune es
    if s.1=s.2 ∨ adjacent t s.1 s.2 then t else s::t

theorem prune_simple (es : List Slot) : noRepeat (prune es) := by
  induction es with
  | nil => exact True.intro
  | cons s es ih =>
    rw [prune]; dsimp only
    split
    · exact ih
    · next ne => exact ⟨fun e => ne (Or.inr e),ih⟩

theorem prune_sub {s : Slot} {es : List Slot} (m : s ∈ prune es) :
    s ∈ es ∧ s.1 ≠ s.2 := by
  induction es with
  | nil => exact False.elim (by simp [prune] at m)
  | cons t es ih =>
    have tail : s ∈ prune es → s ∈ t::es ∧ s.1 ≠ s.2 :=
      fun h => ⟨List.mem_cons.mpr (Or.inr (ih h).1),(ih h).2⟩
    rw [prune] at m; dsimp only at m
    split at m
    · exact tail m
    · next ne =>
      rcases List.mem_cons.mp m with e|k
      · subst t
        exact ⟨List.mem_cons_self _ _,fun h => ne (Or.inl h)⟩
      · exact tail k

theorem prune_keep {u v : Int} {es : List Slot} (m : (u,v) ∈ es) (ne : u ≠ v) :
    adjacent (prune es) u v := by
  induction es with
  | nil => simp at m
  | cons s es ih =>
    rw [prune]; dsimp only
    rcases List.mem_cons.mp m with e|t
    · subst s
      split
      · next a => exact a.resolve_left ne
      · exact Or.inl (List.mem_cons_self _ _)
    · split
      · exact ih t
      · exact (ih t).elim (fun a => Or.inl (List.mem_cons.mpr (Or.inr a)))
          (fun b => Or.inr (List.mem_cons.mpr (Or.inr b)))

def nodes [DecidableEq α] (xs : List α) : List Int := xs.map (code xs)

def edges [DecidableEq α] (xs : List α) (edge : α → α → Bool) : List Slot :=
  prune (pairs (code xs) edge xs xs)

theorem edge_ends [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    {s : Slot} (m : s ∈ edges xs edge) :
    s.1 ∈ nodes xs ∧ s.2 ∈ nodes xs ∧ s.1 ≠ s.2 := by
  obtain ⟨h,ne⟩ := prune_sub m
  obtain ⟨x,y,a,b,_,e⟩ := mem_pairs.mp h
  subst s
  exact ⟨List.mem_map.mpr ⟨x,a,rfl⟩,List.mem_map.mpr ⟨y,b,rfl⟩,ne⟩

theorem edge_of [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (link : edge x y = true) (ne : x≠y) :
    adjacent (edges xs edge) (code xs x) (code xs y) := by
  exact prune_keep (mem_pairs.mpr ⟨x,y,hx,hy,link,rfl⟩) (fun e => ne (code_inj hx hy e))

theorem of_edge [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    (sym : ∀ x y, edge x y = true → edge y x = true)
    {x y : α} (hx : x ∈ xs) (hy : y ∈ xs)
    (adj : adjacent (edges xs edge) (code xs x) (code xs y)) :
    edge x y = true := by
  have one : ∀ a b, a ∈ xs → b ∈ xs → (code xs a,code xs b) ∈ edges xs edge →
      edge a b = true := by
    intro a b ha hb m
    obtain ⟨u,v,hu,hv,h,e⟩ := mem_pairs.mp (prune_sub m).1
    have z := Prod.mk.inj e
    have l := code_inj hu ha z.1
    have r := code_inj hv hb z.2
    subst u; subst v
    exact h
  exact adj.elim (one x y hx hy) (fun h => sym _ _ (one y x hy hx h))

theorem graph_bound [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    (d : uniq xs) {cap : Nat} (lo : 2 ≤ cap)
    (bound : ∀ x, x ∈ xs → ∃ ys : List Int, ys.length ≤ cap ∧
      ∀ y, y ∈ xs → adjacent (edges xs edge) (code xs x) (code xs y) → code xs y ∈ ys) :
    Graph (nodes xs) (edges xs edge) cap := by
  refine ⟨lo,code_diff d (fun _ h => h),fun _ => edge_ends,prune_simple _,?_⟩
  intro i hi
  obtain ⟨x,hx,e⟩ := List.mem_map.mp hi
  subst i
  obtain ⟨ys,h,b⟩ := bound x hx
  have sub : ∀ j, j ∈ incident (code xs x) (edges xs edge) → j ∈ ys := by
    intro j m
    have a := (incident_iff _ _ _).mp m
    have t : j ∈ nodes xs := a.elim (fun h => (edge_ends h).2.1) (fun h => (edge_ends h).1)
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp t
    subst j
    exact b _ hy a
  have le := subset_size (incident_diff _ (prune_simple _)) sub
  rw [incident_size,edges]
  omega

theorem graph_full [DecidableEq α] {xs : List α} (d : uniq xs)
    (edge : α → α → Bool) :
    Graph (nodes xs) (edges xs edge) (xs.length+2) := by
  apply graph_bound d (by omega)
  exact fun _ _ => ⟨nodes xs,by simp [nodes]; omega,fun y hy _ => List.mem_map.mpr ⟨y,hy,rfl⟩⟩

#print axioms graph_full
#print axioms graph_bound
end LoopLock.Network
