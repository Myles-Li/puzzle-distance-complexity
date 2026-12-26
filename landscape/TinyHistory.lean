/-
SPDX-License-Identifier: MIT
把实际 IDA* 的栈与三循环的有序盘面前缀一一对应。
证明实际四向邻居表没有重复。计数结论允许任何列举次序。
-/
import TinyTree
import TraceComplete
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Near OptimalSearch.IDAStar OptimalSearch.AStar.Tie
variable {L M : List (Normal n)} {scale : Nat} {u v : Frame (Normal n)}
  {next : Normal n → List (Normal n)} {log : List (Frame (Normal n))}
  {prune : Bool} {H : Normal n → Nat}

theorem adjacent_clean (x : Normal n) : Distinct (adjacent n x) := by
  unfold adjacent OptimalSearch.Sliding.neighbors
  split
  · refine OptimalSearch.distinct_image ?_ ?_
    · intro _ _ e; exact congrArg Prod.snd e
    apply Ink.fresh_filter
    simp [Sliding.dirs,Distinct]
    omega
  trivial

theorem to_trail (p : Linked (RealEdge n) s u) :
    ∃ L, Trail n s L u.x ∧ L.length=u.g ∧ book u=s::L := by
  induction p with
  | start => exact ⟨[],.stop,rfl,rfl⟩
  | @step v y _ e ih =>
    obtain ⟨a,q,t,f⟩ := ih
    refine ⟨a++[y],q.join (.push e .stop),by simp [t,child],?_⟩
    rw [child_book,f,List.cons_append]

theorem to_stack (q : Trail n x L y) (p : Linked (RealEdge n) s u) (atx : u.x=x) :
    ∃ v, Linked (RealEdge n) s v ∧ v.x=y ∧ v.g=u.g+L.length ∧ book v=book u++L := by
  induction q generalizing u with
  | stop => exact ⟨u,p,atx,rfl,by simp⟩
  | @push x z y l e _ ih =>
    have link : Linked (RealEdge n) s (child u z) := .step p (by rw [atx];exact e)
    obtain ⟨v,b,a,c,h⟩ := ih link rfl
    refine ⟨v,b,a,by simp only [child,List.length_cons] at c ⊢;omega,?_⟩
    rw [h,child_book,List.append_assoc]
    rfl

theorem raw_count (big : 3≤n) (pos : 0<scale)
    (enum : Enumerates (RealEdge n) next) (fresh : ∀ x, Distinct (next x))
    (low : Geo.Along (RealEdge n) (tiny n) (rowGoal n) H scale (2*D n+4))
    (near : Near.Close (RealEdge n) (tiny n) (rowGoal n) H scale 2)
    (bad : IDAStar.trial next H scale (tiny n) (rowGoal n) prune k=
      .failed (some (scale*(2*D n+4))) log) : log.length=prefixes n := by
  have opt := exact_solution big
  have ret := returns_of_reverse (fun _ _ e => edge_rev e) opt.1
  have iff := complete_log enum ret opt pos (two_gap opt) near low bad
  have clean := (clean_visit fresh bad).1
  have heads := (prefix_count big).map (fun l => tiny n::l)
    (fun _ _ _ _ e => (List.cons.inj e).2)
  have exact_size : Count (fun z => z∈log.map book) (prefixes n) := by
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

#print axioms adjacent_clean
#print axioms raw_count
end Geo.Basin.Tiny

