-- 从真实 Hamilton 顶点序提取沿路径的无向邻接。内部点有两个不同邻点。
import LoopNetwork
import LoopTour
namespace LoopLock.Network
open LoopLock

variable {α : Type}

theorem distinct_uniq {xs : List Int} (d : distinct xs) : uniq xs := by
  induction xs with
  | nil => exact True.intro
  | cons i xs ih => exact ⟨d.1,ih d.2⟩

theorem some_at {xs : List α} {i : Nat} (h : i<xs.length) :
    ∃ x, xs.get? i = some x := by
  induction xs generalizing i with
  | nil => simp at h; omega
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ i => exact ih (i:=i) (by simp at h; omega)

theorem neighboring {xs : List Int} {es : List Slot} (p : path es xs)
    {a b : Int} {i : Nat} (u : xs.get? i = some a) (v : xs.get? (i+1) = some b) :
    adjacent es a b := by
  induction xs generalizing i with
  | nil => exact False.elim p
  | cons x xs ih =>
    cases xs with
    | nil => cases i <;> cases v
    | cons y ys =>
      cases i with
      | zero =>
        change some x=some a at u
        change some y=some b at v
        cases u; cases v; exact p.1
      | succ i => exact ih p.2 (i:=i) u v

def near (i j : Int) : Prop := i+1=j ∨ j+1=i

theorem near.flip {a b : Int} (h : near a b) : near b a := Or.symm h

theorem near.distinct {a b : Int} (h : near a b) : a ≠ b := by
  unfold near at h; omega

theorem near.third {a b i j : Int} (ab : near a b) (ai : near a i) (aj : near a j)
    (bi : b ≠ i) (bj : b ≠ j) : i=j := by
  unfold near at *; omega

theorem near.middle {a b c : Int} (ab : near a b) (bc : near b c) (ne : a ≠ c) :
    a+c=2*b := by
  unfold near at *; omega

theorem near_adj {xs : List Int} {es : List Slot} (p : path es xs)
    {a b : Int} (u : a ∈ xs) (v : b ∈ xs) (h : near (code xs a) (code xs b)) :
    adjacent es a b := by
  unfold near code at h
  rcases h with h|h
  · apply neighboring p (at_index u)
    rw [show index a xs+1 = index b xs by omega]
    exact at_index v
  · apply Or.symm
    apply neighboring p (at_index v)
    rw [show index b xs+1 = index a xs by omega]
    exact at_index u

-- 用整数位置表达 Hamilton 排列。这里的全部性质从点序和边表导出。
structure Line (S : α → Prop) (edge : α → α → Prop) (rank : α → Int)
    (m : Int) : Prop where
  bound : ∀ x, S x → 0 ≤ rank x ∧ rank x<m
  inj : ∀ x y, S x → S y → rank x=rank y → x=y
  atRank : ∀ i, 0 ≤ i → i<m → ∃ x, S x ∧ rank x=i
  adj : ∀ x y, S x → S y → near (rank x) (rank y) → edge x y

theorem line_of_order [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    {S : α → Prop} (enum : Enumeration S xs)
    (sym : ∀ x y, edge x y = true → edge y x = true)
    {pi : List Int} (ord : Order (nodes xs) pi) (p : path (edges xs edge) pi) :
    Line S (fun x y => edge x y=true) (fun x => code pi (code xs x)) (pi.length : Int) := by
  have m : ∀ x, S x → code xs x ∈ pi := by
    intro x h
    exact (ord.members _).mpr (List.mem_map.mpr ⟨x,(enum.mem x).mpr h,rfl⟩)
  constructor
  · intro x hx
    have t := index_lt (m x hx)
    rw [code]
    omega
  · intro x y hx hy h
    exact code_inj ((enum.mem _).mpr hx) ((enum.mem _).mpr hy)
        (code_inj (m x hx) (m y hy) h)
  · intro i lo hi
    have n := Int.toNat_of_nonneg lo
    obtain ⟨j,e⟩ := some_at (xs:=pi) (i:=i.toNat) (by omega)
    obtain ⟨mem,b⟩ := index_at (distinct_uniq ord.diff) e
    obtain ⟨x,hx,r⟩ := List.mem_map.mp ((ord.members j).mp mem)
    subst j
    refine ⟨x,(enum.mem x).mp hx,?_⟩
    rw [code,b,n]
  · intro x y hx hy r
    exact of_edge sym ((enum.mem _).mpr hx) ((enum.mem _).mpr hy)
      (near_adj p (m x hx) (m y hy) r)

variable {S : α → Prop} {edge : α → α → Prop} {rank : α → Int} {m : Int}

theorem Line.ne {x y : α} (L : Line S edge rank m)
    (hx : S x) (hy : S y) (ne : x ≠ y) : rank x ≠ rank y :=
  fun e => ne (L.inj _ _ hx hy e)

theorem Line.inner {x : α} (L : Line S edge rank m)
    (lo : 0<rank x) (hi : rank x+1<m) :
    ∃ a b, S a ∧ S b ∧ a≠b ∧ near (rank x) (rank a) ∧ near (rank x) (rank b) := by
  obtain ⟨a,ha,ea⟩ := L.atRank (rank x-1) (by omega) (by omega)
  obtain ⟨b,hb,eb⟩ := L.atRank (rank x+1) (by omega) hi
  have ne : a ≠ b := by intro h; subst a; omega
  exact ⟨a,b,ha,hb,ne,Or.inr (by omega),Or.inl eb.symm⟩

def leaf (S : α → Prop) (edge : α → α → Prop) (x : α) : Prop :=
  ∀ a b, S a → S b → edge x a → edge x b → a=b

theorem Line.leaf_end {x : α} (L : Line S edge rank m)
    (hx : S x) (f : leaf S edge x) : rank x=0 ∨ rank x+1=m := by
  have h := L.bound x hx
  by_cases e : 0<rank x ∧ rank x+1<m
  · obtain ⟨a,b,ha,hb,ne,na,nb⟩ := L.inner e.1 e.2
    exact False.elim (ne (f a b ha hb (L.adj _ _ hx ha na) (L.adj _ _ hx hb nb)))
  · omega

theorem Line.two {x s t : α} (L : Line S edge rank m)
    (hs : S s) (ht : S t) (ds : leaf S edge s) (dt : leaf S edge t)
    (st : s ≠ t) (hx : S x) (xs : x ≠ s) (xt : x ≠ t) :
    ∃ a b, S a ∧ S b ∧ a≠b ∧ near (rank x) (rank a) ∧ near (rank x) (rank b) := by
  have a := L.leaf_end hs ds
  have b := L.leaf_end ht dt
  have ne := L.ne hs ht st
  have ns := L.ne hx hs xs
  have nt := L.ne hx ht xt
  have h := L.bound x hx
  exact L.inner (by omega) (by omega)

#print axioms line_of_order
#print axioms Line.two
end LoopLock.Network
