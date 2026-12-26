-- SPDX-License-Identifier: MIT
-- 按现格 p 读取牌名 A p，解须把每张牌送到该牌名的位置。
-- 统一刻画从两张表中逐格选出置换后，最难一张表需要多少步。
import UncertainExact
import LoopChoices

namespace LoopLock.Tables
open Choice Family.Net
variable {n k d : Int} {P U V A : Board} {w : Word}

def Within (n : Int) (A : Board) (k : Int) :=
  ∃ w, Legal n w ∧ Reaches n A w ∧ (w.length : Int) ≤ k

def Exact (n : Int) (A : Board) (k : Int) :=
  Within n A k ∧ ∀ w, Legal n w → Reaches n A w → k ≤ (w.length : Int)

def Worst (n : Int) (U V : Board) (k : Int) :=
  ∀ A, Both n U V A → Within n A k

def Value (n : Int) (U V : Board) (d : Int) :=
  Worst n U V d ∧ ∃ A, Both n U V A ∧ Exact n A d

theorem run_iff (p : BoardPerm n P) (t : Table n P A) (w : Word) :
    Reaches n A w ↔ Solves n P w := by
  constructor
  · intro h i hi
    exact (h _ (p.valid i hi)).trans (t.2 i hi)
  intro h i hi
  obtain ⟨j,hj,rfl⟩ := p.surj i hi
  exact (h j hj).trans (t.2 j hj).symm

theorem prints (p : BoardPerm n P) (t : Table n P A) (e : Takes n P k) :
    Exact n A k := by
  obtain ⟨⟨w,l,r,c⟩,lo⟩ := e
  exact ⟨⟨w,l,(run_iff p t w).mpr r,c⟩,fun v u g => lo v u ((run_iff p t v).mp g)⟩

theorem Exact.cut (e : Exact n A k) : Within n A d ↔ k ≤ d := by
  constructor
  · rintro ⟨w,l,r,h⟩
    exact Int.le_trans (e.2 w l r) h
  intro h
  obtain ⟨w,l,r,b⟩ := e.1
  exact ⟨w,l,r,Int.le_trans b h⟩

theorem Exact.word (e : Exact n A k) :
    ∃ w, Legal n w ∧ Reaches n A w ∧ (w.length : Int)=k := by
  obtain ⟨w,l,r,b⟩ := e.1
  exact ⟨w,l,r,Int.le_antisymm b (e.2 _ l r)⟩

variable {I : Type} {test : (I → Bool) → Prop} {place : (I → Bool) → Board}

-- 逐位选择，编码可计算。函数在盘外的值从不用于判断相等性。
structure Code (n k : Int) (test : (I → Bool) → Prop) (place : (I → Bool) → Board) : Prop where
  perm : ∀ x, BoardPerm n (place x)
  images : ∀ U V, Table n (place (off I)) U → Table n (place (on I)) V →
    ∀ A, Both n U V A ↔ ∃ x, Table n (place x) A
  different : ∀ x y, Agrees n (place x) (place y) → x=y
  yes : ∀ x, test x → Takes n (place x) k
  no : ∀ x, ¬ test x → Takes n (place x) (k+2)

namespace Code

def chart (n : Int) (place : (I → Bool) → Board) (x : I → Bool) :=
  tableOf n (place x)

theorem encode (h : Code n k test place) (x : I → Bool) : Table n (place x) (chart n place x) := tableOf_ok (h.perm x)

-- 同一张合法填表只能解出一个赋值。
theorem inject (h : Code n k test place) {x y : I → Bool}
    (a : Table n (place x) A) (b : Table n (place y) A) : x=y :=
  h.different _ _ (a.positions (h.perm _) (h.perm _) b)

theorem dichotomy (h : Code n k test place) {x : I → Bool}
    (a : Table n (place x) A) :
    (test x ∧ Exact n A k) ∨ (¬ test x ∧ Exact n A (k+2)) := by
  by_cases s : test x
  · exact .inl ⟨s,prints (h.perm _) a (h.yes _ s)⟩
  exact .inr ⟨s,prints (h.perm _) a (h.no _ s)⟩

theorem cut (h : Code n k test place) {x : I → Bool}
    (a : Table n (place x) A) :
    Within n A k ↔ test x := by
  rcases h.dichotomy a with g|g
  · exact iff_of_true g.2.1 g.1
  exact iff_of_false (fun z => by have := g.2.cut.mp z; omega) g.1

theorem certified (h : Code n k test place)
    (u : Table n (place (off I)) U) (v : Table n (place (on I)) V) :
    Worst n U V (k+2) := by
  intro A m
  obtain ⟨x,t⟩ := (h.images U V u v A).mp m
  rcases h.dichotomy t with g|g
  · exact g.2.cut.mpr (by omega)
  exact g.2.1

theorem reduction (h : Code n k test place)
    (u : Table n (place (off I)) U) (v : Table n (place (on I)) V) :
    Worst n U V k ↔ ∀ x, test x := by
  constructor
  · intro a x
    have e := h.encode x
    exact (h.cut e).mp (a _ ((h.images _ _ u v _).mpr ⟨x,e⟩))
  intro f A m
  obtain ⟨x,t⟩ := (h.images U V u v A).mp m
  exact (h.cut t).mpr (f x)

theorem values (h : Code n k test place)
    (u : Table n (place (off I)) U) (v : Table n (place (on I)) V) :
    ((∀ x, test x) ∧ Value n U V k) ∨
    ((∃ x, ¬ test x) ∧ Value n U V (k+2)) := by
  by_cases f : ∀ x, test x
  · exact .inl ⟨f,(h.reduction u v).mpr f,U,
      (h.images _ _ u v _).mpr ⟨_,u⟩,prints (h.perm _) u (h.yes _ (f _))⟩
  have b : ∃ x, ¬ test x := by
    apply Classical.byContradiction
    intro t
    exact f (fun x => Classical.byContradiction (fun a => t ⟨x,a⟩))
  obtain ⟨x,g⟩ := b
  have e := h.encode x
  exact .inr ⟨⟨x,g⟩,h.certified u v,_,(h.images _ _ u v _).mpr ⟨x,e⟩,
       prints (h.perm _) e (h.no _ g)⟩

#print axioms reduction
#print axioms values
end Code
end LoopLock.Tables

