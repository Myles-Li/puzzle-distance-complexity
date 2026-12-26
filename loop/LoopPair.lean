-- 两输入变量按奇偶改名，再把第一公式与合取式送往不交并。
import LoopSeparate
import LoopLinear
namespace LoopLock.SumGraph
open LoopLock.SAT (Literal Clause Raw RawSat Three)
open LoopLock.Sparse (labelsV graphE graph_ok m_bound mSize pc_iff pc_unsat)

def renameLit (c : Bool) (p : Literal) : Literal := (tag c p.1,p.2)
def rename (c : Bool) (xs : Raw) : Raw := xs.map (fun a => a.map (renameLit c))
def pair (xs ys : Raw) : Raw := rename false xs ++ rename true ys

theorem rename_three {xs : Raw} (c : Bool) (h : Three xs) : Three (rename c xs) := by
  intro p m
  obtain ⟨a,k,e⟩ := List.mem_map.mp m
  subst p
  rw [List.length_map]
  exact h _ k

theorem pair_three {xs ys : Raw} (h : Three xs) (k : Three ys) : Three (pair xs ys) :=
  fun p m => (mem_cat.mp m).elim (rename_three false h p) (rename_three true k p)

theorem pair_length (xs ys : Raw) : (pair xs ys).length=xs.length+ys.length := by
  simp [pair,rename]

theorem pair_sat (xs ys : Raw) : RawSat (pair xs ys) ↔ RawSat xs ∧ RawSat ys := by
  constructor
  · rintro ⟨f,h⟩
    have t : ∀ c (a : Clause), a.map (renameLit c) ∈ pair xs ys →
        ∃ p, p ∈ a ∧ f (tag c p.1) = p.2 := by
      intro c a m
      obtain ⟨q,b,e⟩ := h _ m
      obtain ⟨p,k,r⟩ := List.mem_map.mp b
      subst q
      exact ⟨p,k,e⟩
    exact ⟨⟨fun i => f (tag false i),fun a m =>
      t false a (mem_cat.mpr (Or.inl (List.mem_map.mpr ⟨a,m,rfl⟩)))⟩,
      ⟨fun i => f (tag true i),fun a m =>
      t true a (mem_cat.mpr (Or.inr (List.mem_map.mpr ⟨a,m,rfl⟩)))⟩⟩
  · rintro ⟨⟨f,h⟩,⟨g,k⟩⟩
    refine ⟨fun i => if color i then g (raw i) else f (raw i),?_⟩
    intro a m
    rcases mem_cat.mp m with b|b
    · obtain ⟨z,hz,e⟩ := List.mem_map.mp b
      subst a
      obtain ⟨p,hp,d⟩ := h _ hz
      exact ⟨renameLit false p,List.mem_map.mpr ⟨p,hp,rfl⟩,
        by simp [renameLit,tag_color,tag_raw,d]⟩
    · obtain ⟨z,hz,e⟩ := List.mem_map.mp b
      subst a
      obtain ⟨p,hp,d⟩ := k _ hz
      exact ⟨renameLit true p,List.mem_map.mpr ⟨p,hp,rfl⟩,
        by simp [renameLit,tag_color,tag_raw,d]⟩

def pairV (xs ys : Raw) := unionV (labelsV xs) (labelsV (pair xs ys))
def pairE (xs ys : Raw) := unionE (graphE xs) (graphE (pair xs ys))
def pairN (xs ys : Raw) := side (pairV xs ys) 4
def pairP (xs ys : Raw) := graphBoard (pairN xs ys) (pairV xs ys) (pairE xs ys) 4
def pairK (xs ys : Raw) : Int := 10*((pairV xs ys).length : Int)+6

variable {xs ys : Raw}

theorem graph_pair (h : Three xs) (k : Three ys) : Graph (pairV xs ys) (pairE xs ys) 4 :=
  union_graph (graph_ok h) (graph_ok (pair_three h k))

theorem pair_pc (h : Three xs) (k : Three ys) :
    pc (pairV xs ys) (pairE xs ys)=3 ↔ RawSat xs ∧ ¬RawSat ys := by
  have f := pair_three h k
  rw [pairV,pairE,sum_pc (graph_ok h).points (graph_ok f).points]
  have p := (pc_iff f).trans (pair_sat _ _)
  have q := (pc_unsat f).trans (not_congr (pair_sat _ _))
  by_cases a : RawSat xs
  · rw [(pc_iff h).mpr a]
    by_cases b : RawSat ys
    · rw [p.mpr ⟨a,b⟩]; simp [b]
    · rw [q.mpr (fun m => b m.2)]; simp [a,b]
  · rw [(pc_unsat h).mpr a,q.mpr (fun m => a m.1)]; simp [a]

theorem pair_reachable (h : Three xs) (k : Three ys) : Reachable (pairN xs ys) (pairP xs ys) :=
  graph_reachable (graph_pair h k) (Int.le_refl _)

theorem exact_pair (h : Three xs) (k : Three ys) :
    (distance (pairN xs ys) (pairP xs ys) (pair_reachable h k) : Int)=pairK xs ys
      ↔ RawSat xs ∧ ¬RawSat ys := by
  have t := graph_distance (graph_pair h k) (Int.le_refl _)
  rw [←pair_pc h k]
  unfold pairK pairP pairN
  omega

theorem pair_size (h : Three xs) (k : Three ys) :
    pairN xs ys ≤ 2592*(xs.length : Int)+1296*(ys.length : Int)+1081 := by
  have a := m_bound h
  have b := m_bound (pair_three h k)
  rw [pair_length] at b
  unfold mSize at a b
  rw [pairN,side,pairV,union_length]
  omega

#print axioms pair_pc
#print axioms exact_pair
#print axioms pair_size
end LoopLock.SumGraph
