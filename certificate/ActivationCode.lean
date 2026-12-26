-- SPDX-License-Identifier: MIT
-- 单元的有向生成树。每轮按列表顺序找到首个门与已接区域相邻的单元。
import FeedCode

namespace Upper
open TileCharge Units

deriving instance DecidableEq for Upper.Unit

def Tree.test : Tree → Cell → Bool
  | .dot c,x => decide (x = c)
  | .box m,x => decide (x ∈ m.labels)
  | .join a b _,x => a.test x || b.test x

theorem Tree.test_iff (t : Tree) (x : Cell) : t.test x = true ↔ t.Has x := by
  induction t with
  | dot => simp [test,Has]
  | box => simp [test,Has]
  | join a b _ ih ik => simp [test,Has,ih,ik]

namespace Units

def neighbors (p : Cell) : List Cell :=
  [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)]

theorem neighbors_iff (x p : Cell) : x ∈ neighbors p ↔ Adj x p := by
  rcases x with ⟨a,b⟩
  simp [neighbors,Adj]
  omega

def seek (t : Tree) (u : Unit) := Scan.pick t.test (neighbors u.gate)
def next (t : Tree) (r : Net) := Scan.pick (fun u => (seek t u).isSome) r

def remove (u : Unit) : Net → Net
  | [] => []
  | a::r => if u = a then r else a::remove u r

def grow : Nat → Tree → Net → Tree
  | 0,t,_ => t
  | k+1,t,r =>
    match next t r with
    | none => t
    | some u =>
      let p := (seek t u).getD t.root
      grow k (.join t u.tree p) (remove u r)

def build (root : Unit) (s : Net) := grow s.length root.tree (remove root s)

variable {s r : Net} {t : Tree} {u : Unit} {x : Cell}

theorem picked (hit : next t r = some u) :
    u ∈ r ∧ t.Has ((seek t u).getD t.root) ∧ Adj ((seek t u).getD t.root) u.gate := by
  obtain ⟨mem,ok⟩ := Scan.found hit
  refine ⟨mem,?_⟩
  cases eq : seek t u with
  | none => simp [eq] at ok
  | some x =>
    obtain ⟨near,lit⟩ := Scan.found eq
    exact ⟨(t.test_iff _).mp lit,(neighbors_iff _ _).mp near⟩

theorem halted (cut : Split s t r) (reach : Reach s t.root) (hit : next t r = none) :
    r = [] := by
  by_cases empty : r = []
  · exact empty
  obtain ⟨v,mem,p,inTree,edge⟩ := advance cut reach empty
  have no := Scan.empty hit mem
  change (seek t v).isSome ≠ true at no
  cases atGate : seek t v with
  | none =>
    have noAt := Scan.empty atGate ((neighbors_iff p v.gate).mpr edge)
    exact False.elim (noAt ((t.test_iff _).mpr inTree))
  | some => simp [atGate] at no

theorem remove_ok (hs : Packed s) (hu : u ∈ s) :
    let t := remove u s
    Packed t ∧ (∀ i, u.Has i → ¬ Has t i) ∧
      (∀ v, v ∈ s ↔ v = u ∨ v ∈ t) ∧
      (∀ w, total w s = w u + total w t) ∧ s.length = t.length + 1 := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := hs
    by_cases eq : u = a
    · subst a
      rw [remove,if_pos rfl]
      exact ⟨hs,ha,fun _ => List.mem_cons,fun _ => rfl,rfl⟩
    have mem := (List.mem_cons.mp hu).resolve_left eq
    obtain ⟨ht,dis,cov,wt,le⟩ := ih hs mem
    have sub (i : Cell) (h : Has (remove u s) i) : Has s i := by
      obtain ⟨v,hv,g⟩ := h
      exact ⟨v,(cov v).mpr (.inr hv),g⟩
    rw [remove,if_neg eq]
    refine ⟨⟨fun i hi g => ha i hi (sub i g),ht⟩,?_,?_,?_,by simp [le]⟩
    · intro i hi g
      exact (has_cons.mp g).elim (fun p => ha i p ⟨u,mem,hi⟩) (dis i hi)
    · intro v
      simp only [List.mem_cons,cov,or_left_comm]
    intro w
    simp only [total,wt w]
    omega

theorem insert_ok (cut : Split s t r) (hu : u ∈ r) (hx : t.Has x) (adj : Adj x u.gate) :
    Split s (.join t u.tree x) (remove u r) ∧ r.length = (remove u r).length + 1 := by
  obtain ⟨good,pack,dis,cov,cnt⟩ := cut
  obtain ⟨pg,after,full,wt,le⟩ := remove_ok pack hu
  have eq : u.tree.units = [u] := by cases u <;> rfl
  have sep : t.Sep u.tree := fun i hi g => dis i hi ⟨u,hu,g⟩
  refine ⟨⟨⟨good,u.good,hx,adj,sep⟩,pg,?_,?_,?_⟩,le⟩
  · intro i hi h
    cases hi with
    | inl p =>
      obtain ⟨v,hv,g⟩ := h
      exact dis i p ⟨v,(full v).mpr (.inr hv),g⟩
    | inr p => exact after i p h
  · intro v
    rw [cov v, full v, Tree.units, mem_cat, eq]
    simp [or_assoc]
  intro w
  rw [cnt w,wt w,Tree.units,total_cat,eq,total,total]
  omega

theorem done_ok (cut : Split s t []) : Assembled s t.root t := by
  obtain ⟨g,_,_,cov,cnt⟩ := cut
  exact ⟨g,rfl,fun v => by simpa using cov v,
    by rw [cnt,total,(tree_counts t).1,Nat.add_zero],
    by rw [cnt,total,(tree_counts t).2,Nat.add_zero]⟩

theorem grow_ok {k : Nat} (le : r.length ≤ k) (cut : Split s t r) (reach : Reach s t.root) :
    Assembled s t.root (grow k t r) := by
  induction k generalizing r t with
  | zero =>
    cases r with
    | cons => simp at le
    | nil => exact done_ok cut
  | succ k ih =>
    rw [grow]
    cases hit : next t r with
    | none =>
      have e := halted cut reach hit
      subst r
      exact done_ok cut
    | some v =>
      obtain ⟨mem,lit,edge⟩ := picked hit
      obtain ⟨more,len⟩ := insert_ok cut mem lit edge
      exact ih (by omega) more reach

theorem build_ok (h : Packed s) (hu : u ∈ s) (reach : Reach s u.gate) :
    Assembled s u.gate (build u s) := by
  obtain ⟨hr,dis,cov,cnt,len⟩ := remove_ok h hu
  have eq : u.tree.units = [u] := by cases u <;> rfl
  apply grow_ok (by omega) _ reach
  exact ⟨u.good,hr,dis,fun v => by simp [cov v,eq],fun w => by simp [cnt w,eq,total]⟩

open Physical (Pos Board Walk emb)

def drive (u : Unit) (s : Net) {n : Nat} (β : Pos n) := (build u s).solution β

theorem drive_ok {n : Nat} {β : Pos n} {B : Board n}
    (board : Network.Exact B s) (packed : Packed s)
    (member : u ∈ s) (root : u.gate = emb β) (reach : Reach s (emb β))
    (win : ∀ p, Has s p → On n p) :
    let qs := drive u s β
    Walk β B β qs id β ∧ qs.length + 2 = 6*total Unit.boxes s + 2*total Unit.dots s ∧
      ∀ p, p ∈ (β :: qs).map emb ↔ Has s p := by
  let a := build u s
  have ok : Assembled s u.gate a := build_ok packed member (by rwa [root])
  have g := ok.1
  have w : a.Within n := fun i hi => win _ ((ok.has i).mp hi)
  have start := ok.2.1.trans root
  obtain ⟨sol,_,len⟩ := Tree.solve g w start
  rw [ok.2.2.2.1,ok.2.2.2.2] at len
  have eq : B = a.board β := by
    apply Network.exact_unique board
    refine ⟨fun m hm => Tree.square β g w ((ok.box m).mpr hm),?_⟩
    intro i hi
    have out (m : Mark) (hm : m ∈ a.marks) : emb i ∉ m.support := hi m ((ok.box m).mp hm)
    rw [Tree.board,Tree.stable out,index_emb]
  subst B
  refine ⟨sol,len,?_⟩
  intro c
  change c ∈ (β :: a.solution β).map emb ↔ _
  rw [(Tree.visited g w start c).2,ok.has]

#print axioms grow_ok
#print axioms build_ok
#print axioms drive_ok

-- MARKER
end Units
end Upper
