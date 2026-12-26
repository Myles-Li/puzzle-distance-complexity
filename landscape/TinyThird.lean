/-
SPDX-License-Identifier: MIT
三循环盘折扣超过一步且小于两步时的首次失败。原始树展开数少 P，
不同盘数比最后失败轮少二，恰排除了两个目标邻盘。
-/
import NearThird
import NearSharp
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
variable {scale c0 : Nat} {next : Normal n → List (Normal n)} {prune : Bool}
  {log : List (Frame (Normal n))}

def shortCount (n : Nat) := arms n+(D n+2)*peaks n
def BeforeLast (l : List (Normal n)) :=
  ∃ x b, Trail n (tiny n) l x ∧ Walk (RealEdge n) x b (rowGoal n) ∧
    l.length+b=2*D n+4 ∧ 2≤b

theorem earlier_count (big : 3≤n) : Count (BeforeLast (n:=n)) (shortCount n) := by
  have full := (first_count big).union (later_count big (k:=D n+2) (by omega))
    (fun _ a b => Nat.not_lt_of_le a.2 b.2.1)
  apply full.matching
  intro l
  constructor
  · rintro ⟨x,b,p,q,total,two⟩
    have short : Short l := ⟨_,_,p,q,total,by omega⟩
    by_cases cut : l.length≤D n
    · exact .inl ⟨short,cut⟩
    exact .inr ⟨short,by omega,by omega⟩
  rintro (⟨⟨x,b,p,q,total,_⟩,high⟩|⟨⟨x,b,p,q,total,_⟩,_,high⟩)
  all_goals exact ⟨x,b,p,q,total,by omega⟩

theorem early_distinct (big : 3≤n)
    (iff : ∀ v, v∈log ↔ TwoLeft (RealEdge n) (tiny n) (rowGoal n) (2*D n+4) v) :
    cardinal (log.map Frame.x)+3=boards n := by
  have opt := exact_solution big
  obtain ⟨two,paths⟩ := neighbors big
  have near : Count (Tiny.Close (n:=n)) 3 := by
    apply (Count.single (rowGoal n)).union two
    intro y same e
    subst y
    have := delta e
    omega
  let xs := dedup (log.map Frame.x)
  have one := Count.from_list (dedup_distinct (log.map Frame.x))
    (P:=fun x => x∈log.map Frame.x) (fun x => mem_dedup _ _)
  have full := one.union near (by
    intro x m off
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    obtain ⟨link,b,_,eq,far⟩ := (iff _).1 hv
    have p := link.good.1
    rcases off with goal|edge
    · rw [goal] at p
      have := opt.2 _ p
      omega
    have := opt.2 _ (.snoc p (edge_rev edge))
    omega)
  have mapped : Count (Interval (n:=n)) (xs.length+3) := by
    apply full.matching
    intro x
    constructor
    · rintro ⟨k,b,p,q,eq⟩
      by_cases far : 2≤b
      · obtain ⟨l,trail,len⟩ := record p
        obtain ⟨v,link,same,size,_⟩ := to_stack trail .start rfl
        simp only [root,Nat.zero_add] at size
        exact .inl (List.mem_map.mpr ⟨v,(iff _).2
          ⟨link,b,by rw [same];exact q,by omega,far⟩,same⟩)
      right
      have small : b=0 ∨ b=1 := by omega
      rcases small with rfl|rfl
      · cases q;exact Or.inl rfl
      cases q with
      | snoc w e => cases w;exact Or.inr (edge_rev e)
    rintro (m|rfl|edge)
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
      obtain ⟨link,b,q,eq,_⟩ := (iff _).1 hv
      exact ⟨_,_,link.good.1,q,eq⟩
    · exact ⟨_,0,opt.1,.root,rfl⟩
    exact paths _ edge
  exact mapped.unique (exact_interval big)

theorem early_size (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (large : scale<c0) (small : c0<scale*2)
    (bad : IDAStar.trial next (discount (RealEdge n) (rowGoal n) scale c0) scale
      (tiny n) (rowGoal n) prune k=.failed (some (scale*(2*D n+4)-scale)) log) :
    log.length=shortCount n ∧ cardinal (log.map Frame.x)+3=boards n := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  have iff := early_log enum ret opt pos (two_gap opt) large small bad
  refine ⟨?_,early_distinct big iff⟩
  have clean := (clean_visit fresh bad).1
  have heads := (earlier_count big).map (fun l => tiny n::l)
    (fun _ _ _ _ e => (List.cons.inj e).2)
  have exact_size : Count (fun z => z∈log.map book) (shortCount n) := by
    apply heads.matching
    intro z
    constructor
    · intro m
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
      obtain ⟨link,b,w,eq,long⟩ := (iff u).1 mu
      obtain ⟨a,p,l,h⟩ := to_trail link
      exact ⟨a,⟨_,b,p,w,by omega,long⟩,h.symm⟩
    rintro ⟨a,⟨x,b,p,w,eq,long⟩,rfl⟩
    obtain ⟨v,link,same,len,h⟩ := to_stack p .start rfl
    simp only [root,Nat.zero_add] at len
    refine List.mem_map.mpr ⟨v,(iff _).2 ⟨link,b,by rw [same];exact w,by omega,long⟩,?_⟩
    rw [h]
    rfl
  have size := (Count.from_list clean (fun _ => Iff.rfl)).unique exact_size
  rw [List.length_map] at size
  exact size

#print axioms early_size
end Geo.Basin.Tiny

