-- SPDX-License-Identifier: MIT
-- 逐格编译正交图。查询只比较格坐标，无需决定顶点是否相等。
import RibbonDouble
import TRVBEnum
namespace RibbonLayout
open DirectedTRVB DirectedTRVB.Cubic TileCharge

inductive Site (W : Type) where
  | base
  | vertex (v : DirectedTRVB.Cubic.Point W)
  | inner (e : Link W) (i : Nat)
  deriving DecidableEq

variable {W : Type}

def Site.atCell (a : Drawing W) : Site W → Cell
  | .base => origin
  | .vertex v => a.loc v
  | .inner e i => (a.edge e).pos i

def Site.Legal (a : Drawing W) : Site W → Prop
  | .base | .vertex _ => True
  | .inner e i => 0 < i ∧ i < (a.edge e).len

namespace Drawing

def innerSites (e : Link W) : Nat → List (Site W)
  | 0 => []
  | k+1 => Site.inner e (k+1) :: innerSites e k

def siteGroup (a : Drawing W) (w : Option W) : List (Site W) :=
  [Site.vertex (w,false), Site.vertex (w,true)] ++
  gather (fun e => innerSites e ((a.edge e).len - 1))
    [Link.rigid w, Link.free (w,false), Link.free (w,true)]

def sites (a : Drawing W) (u : DirectedTRVB.Enum W) : List (Site W) :=
  Site.base :: gather a.siteGroup (none :: u.seq.map some)

def seekSite (a : Drawing W) (x : Cell) : List (Site W) → Option (Site W)
  | [] => none
  | s :: l => if Site.atCell a s = x then some s else a.seekSite x l

def lookup (a : Drawing W) (u : DirectedTRVB.Enum W) (x : Cell) : Option (Site W) :=
  a.seekSite x (a.sites u)

variable {a : Drawing W} {d : Digraph W} {m : Int}
  {e : Link W} {s t : Site W} {x : Cell} {i : Nat}

theorem Valid.site_bound (h : a.Valid d m) (hs : Site.Legal a s) :
    InBox m (Site.atCell a s) := by
  cases s with
  | base => exact h.bounds (.rigid none) origin ⟨0, Nat.zero_le _, h.head _⟩
  | vertex v => exact h.vertices v
  | inner e i => exact h.bounds e _ ⟨i, Nat.le_of_lt hs.2, rfl⟩

theorem Valid.site_inj (h : a.Valid d m) (hs : Site.Legal a s) (ht : Site.Legal a t)
    (eq : Site.atCell a s = Site.atCell a t) : s = t := by
  cases s <;> cases t <;> simp only [Site.Legal, Site.atCell] at hs ht eq
  · rfl
  · exact False.elim (h.off _ eq.symm)
  · rename_i e i
    exact False.elim ((h.inner e _ ⟨i,ht.1,ht.2,rfl⟩).1 eq.symm)
  · exact False.elim (h.off _ eq)
  · exact congrArg Site.vertex (h.unique _ _ eq)
  · rename_i v e i
    exact False.elim ((h.inner e _ ⟨i,ht.1,ht.2,rfl⟩).2 v eq.symm)
  · rename_i e i
    exact False.elim ((h.inner e _ ⟨i,hs.1,hs.2,rfl⟩).1 eq)
  · rename_i e i v
    exact False.elim ((h.inner e _ ⟨i,hs.1,hs.2,rfl⟩).2 v eq)
  · rename_i e i f j
    by_cases ef : e = f
    · subst f
      exact congrArg (Site.inner e)
        ((h.simple e).inj i j (Nat.le_of_lt hs.2) (Nat.le_of_lt ht.2) eq)
    · have ends := h.meet e f _ ⟨i,Nat.le_of_lt hs.2,rfl⟩ ⟨j,Nat.le_of_lt ht.2,eq.symm⟩ ef
      exact False.elim ((h.simple e).not_end ⟨i,hs.1,hs.2,rfl⟩ ends.1)

theorem innerSites_iff {k : Nat} :
    s ∈ innerSites e k ↔ ∃ i, 0 < i ∧ i ≤ k ∧ s = .inner e i := by
  induction k with
  | zero =>
    constructor
    · intro h; contradiction
    · rintro ⟨i,pi,hi,_⟩; omega
  | succ k ih =>
    rw [innerSites, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,pi,hi,rfl⟩)
      · exact ⟨k+1,by omega,by omega,rfl⟩
      · exact ⟨i,pi,by omega,rfl⟩
    · rintro ⟨i,pi,hi,rfl⟩
      by_cases z : i = k+1
      · subst i; exact Or.inl rfl
      · exact Or.inr ⟨i,pi,by omega,rfl⟩

def siteHome : Site W → Option (Option W)
  | .base => none
  | .vertex v => some v.1
  | .inner e _ => some (Cubic.src e).1

theorem siteGroup_iff {w : Option W} :
    s ∈ a.siteGroup w ↔ Site.Legal a s ∧ siteHome s = some w := by
  rw [siteGroup, mem_plus, mem_gather]
  constructor
  · rintro (h | ⟨e,he,hi⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact ⟨trivial,rfl⟩
    · obtain ⟨j,pj,hj,rfl⟩ := innerSites_iff.mp hi
      refine ⟨⟨pj,by omega⟩,?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl
  · rintro ⟨legal,home⟩
    cases s with
    | base => contradiction
    | vertex v =>
      rcases v with ⟨v,b⟩
      have eq : v = w := Option.some.inj home
      subst v
      left; cases b <;> simp
    | inner e i =>
      right
      refine ⟨e,?_,innerSites_iff.mpr ⟨i,legal.1,?_,rfl⟩⟩
      · have eq : (Cubic.src e).1 = w := Option.some.inj home
        subst w
        rcases e with v | ⟨v,b⟩
        · simp [Cubic.src]
        · cases b <;> simp [Cubic.src]
      · have := legal.2; omega

theorem sites_iff (u : DirectedTRVB.Enum W) :
    s ∈ a.sites u ↔ Site.Legal a s := by
  rw [sites,List.mem_cons,mem_gather]
  constructor
  · rintro (rfl|⟨_,_,h⟩)
    · trivial
    · exact (siteGroup_iff.mp h).1
  · intro hs
    have all : ∀ w : Option W, w ∈ none :: u.seq.map some := by
      rintro (_|w)
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w,u.every w,rfl⟩)
    cases s with
    | base => exact Or.inl rfl
    | vertex v => exact Or.inr ⟨v.1,all _,siteGroup_iff.mpr ⟨hs,rfl⟩⟩
    | inner e _ => exact Or.inr ⟨(Cubic.src e).1,all _,siteGroup_iff.mpr ⟨hs,rfl⟩⟩

theorem seekSite_some {l : List (Site W)} (hit : a.seekSite x l = some s) :
    s ∈ l ∧ Site.atCell a s = x := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    simp only [seekSite] at hit
    split at hit
    · rename_i eq
      cases hit
      exact ⟨by simp, eq⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hit).1, (ih hit).2⟩

theorem seekSite_none {l : List (Site W)} :
    a.seekSite x l = none ↔ ∀ s ∈ l, Site.atCell a s ≠ x := by
  induction l with
  | nil => simp [seekSite]
  | cons t l ih =>
    rw [seekSite]
    split
    · rename_i eq
      exact ⟨fun h => by contradiction, fun h => False.elim (h t (by simp) eq)⟩
    · rename_i ne
      rw [ih]
      constructor
      · intro h s hs
        rcases List.mem_cons.mp hs with rfl|h'
        · exact ne
        · exact h _ h'
      · exact fun h s hs => h s (List.mem_cons_of_mem _ hs)

theorem lookup_legal (u : DirectedTRVB.Enum W) (hit : a.lookup u x = some s) :
    Site.Legal a s ∧ Site.atCell a s = x :=
  ⟨(sites_iff u).mp (seekSite_some hit).1, (seekSite_some hit).2⟩

theorem lookup_empty (u : DirectedTRVB.Enum W) :
    a.lookup u x = none ↔ ∀ s, Site.Legal a s → Site.atCell a s ≠ x := by
  simp only [lookup, seekSite_none, sites_iff]

theorem Valid.lookup_none (_h : a.Valid d m) (u : DirectedTRVB.Enum W) :
    a.lookup u x = none ↔ ∀ s, Site.Legal a s → Site.atCell a s ≠ x := lookup_empty u

theorem Valid.lookup_site (h : a.Valid d m) (u : DirectedTRVB.Enum W)
    (hs : Site.Legal a s) : a.lookup u (Site.atCell a s) = some s := by
  cases hit : a.lookup u (Site.atCell a s) with
  | none => exact False.elim ((lookup_empty u).mp hit s hs rfl)
  | some t =>
    have ok := lookup_legal u hit
    exact congrArg some (h.site_inj ok.1 hs ok.2)

theorem Valid.lookup_iff (h : a.Valid d m) (u : DirectedTRVB.Enum W) :
    a.lookup u x = some s ↔ Site.Legal a s ∧ Site.atCell a s = x := by
  refine ⟨lookup_legal u,?_⟩
  rintro ⟨hs,rfl⟩
  exact h.lookup_site u hs

theorem Valid.lookup_bound (h : a.Valid d m) (u : DirectedTRVB.Enum W)
    (hit : a.lookup u x = some s) : InBox m x :=
  (lookup_legal u hit).2 ▸ h.site_bound (lookup_legal u hit).1

theorem Valid.lookup_outside (h : a.Valid d m) (u : DirectedTRVB.Enum W)
    (out : ¬InBox m x) : a.lookup u x = none := by
  cases hit : a.lookup u x with
  | none => rfl
  | some _ => exact False.elim (out (h.lookup_bound u hit))

theorem Valid.lookup_base (h : a.Valid d m) (u : DirectedTRVB.Enum W) :
    a.lookup u origin = some .base := h.lookup_site u (s := .base) trivial

theorem Valid.lookup_vertex (h : a.Valid d m) (u : DirectedTRVB.Enum W) (v : Point W) :
    a.lookup u (a.loc v) = some (.vertex v) := h.lookup_site u (s := .vertex v) trivial

theorem Valid.lookup_inner (h : a.Valid d m) (u : DirectedTRVB.Enum W) (e : Link W)
    (i : Nat) (pi : 0 < i) (hi : i < (a.edge e).len) :
    a.lookup u ((a.edge e).pos i) = some (.inner e i) :=
  h.lookup_site u (s := .inner e i) ⟨pi,hi⟩

-- 每个站位恰好枚举一次，顶点和弧内点互不重叠。
theorem innerSites_apart (e : Link W) (k : Nat) : Apart (innerSites e k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih⟩
    intro h
    obtain ⟨j,_,hj,eq⟩ := innerSites_iff.mp h
    have := (Site.inner.inj eq).2
    omega

def innerOwner : Site W → Option (Link W)
  | .inner e _ => some e
  | _ => none

theorem siteGroup_apart (a : Drawing W) (w : Option W) : Apart (a.siteGroup w) := by
  apply apart_join
  · simp [Apart]
  · apply apart_gather (owner := innerOwner)
    · simp [Apart]
    · exact fun e => innerSites_apart e _
    · intro e s hs
      obtain ⟨_,_,_,rfl⟩ := innerSites_iff.mp hs
      rfl
  · intro s hs hit
    obtain ⟨_,_,inlist⟩ := mem_gather.mp hit
    obtain ⟨_,_,_,rfl⟩ := innerSites_iff.mp inlist
    simp at hs

theorem option_apart {l : List W} (h : Apart l) : Apart (l.map some) := by
  induction l with
  | nil => trivial
  | cons v l ih =>
    refine ⟨?_,ih h.2⟩
    intro hit
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hit
    exact h.1 (Option.some.inj e ▸ hx)

theorem sites_apart (a : Drawing W) (u : DirectedTRVB.Enum W) : Apart (a.sites u) := by
  refine ⟨?_,apart_gather ⟨?_,option_apart u.clean⟩ siteHome a.siteGroup_apart ?_⟩
  · intro hit
    obtain ⟨w,_,hs⟩ := mem_gather.mp hit
    have := (siteGroup_iff.mp hs).2
    contradiction
  · simp
  · exact fun _ _ hs => (siteGroup_iff.mp hs).2

theorem innerSites_len (e : Link W) (k : Nat) : (innerSites e k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [innerSites,List.length_cons,ih]

theorem siteGroup_len (a : Drawing W) (w : Option W) :
    (a.siteGroup w).length = 2 + ((a.edge (.rigid w)).len - 1) +
      ((a.edge (.free (w,false))).len - 1) + ((a.edge (.free (w,true))).len - 1) := by
  simp only [siteGroup,gather,List.length_append,List.length_cons,List.length_nil,
    innerSites_len]
  omega

-- 输入给出弧长上界 L 时，一次顺序查找只需扫描这么多站位。
theorem sites_len_le (u : DirectedTRVB.Enum W) {L : Nat}
    (bound : ∀ e, (a.edge e).len ≤ L) :
    (a.sites u).length ≤ 1 + (2+3*L)*(u.seq.length+1) := by
  have aux : ∀ l : List (Option W), (gather a.siteGroup l).length ≤ (2+3*L)*l.length := by
    intro l
    induction l with
    | nil => simp [gather]
    | cons w l ih =>
      rw [gather,List.length_append,List.length_cons,Nat.mul_succ,siteGroup_len]
      have := bound (.rigid w)
      have := bound (.free (w,false))
      have := bound (.free (w,true))
      omega
  have h := aux (none :: u.seq.map some)
  rw [List.length_cons,List.length_map] at h
  rw [sites,List.length_cons,Nat.add_comm 1]
  exact Nat.succ_le_succ h

theorem Valid.lookup_enum_eq (h : a.Valid d m) (u v : DirectedTRVB.Enum W) :
    a.lookup u = a.lookup v := by
  funext x
  cases hit : a.lookup u x with
  | none => exact ((h.lookup_none v).mpr ((h.lookup_none u).mp hit)).symm
  | some _ => exact ((h.lookup_iff v).mpr ((h.lookup_iff u).mp hit)).symm

end Drawing
end RibbonLayout
