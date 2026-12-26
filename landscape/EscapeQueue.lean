/-
SPDX-License-Identifier: MIT
按深度选取的分层广度优先。只保存已展开的不同盘及各自的生成深度。
根和已展开盘的所有邻居给出完整候选集合，首次生成严格更低分盘即停。
规则只读取已存深度，实际最短距离由归纳推出。
-/
import EscapeCode
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
namespace Geo.Basin.Breadth
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

abbrev Log (n : Nat) := List (Normal n × Nat)
variable {C D E : Log n}

def boards (C : Log n) := C.map Prod.fst
def Generated (s : Normal n) (C : Log n) (x : Normal n) (k : Nat) :=
  (x=s ∧ k=0) ∨ ∃ y l, (y,l)∈C ∧ RealEdge n y x ∧ k=l+1
def Pending (s : Normal n) (C : Log n) (x : Normal n) (k : Nat) :=
  x∉boards C ∧ Generated s C x k
def Pick (s : Normal n) (C : Log n) (x : Normal n) (k : Nat) :=
  Pending s C x k ∧ ∀ y l, Pending s C y l → k≤l
def Done (s : Normal n) (C : Log n) :=
  ∃ x k, Generated s C x k ∧ score n x<score n s

inductive Run (s : Normal n) (C : Log n) : Log n → Prop where
  | stay : Run s C C
  | push {D : Log n} {y : Normal n} {k : Nat}
      (p : Run s C D) (more : ¬Done s D) (first : Pick s D y k) : Run s C ((y,k)::D)

theorem Run.join (p : Run s C D) (q : Run s D E) : Run s C E := by
  induction q with
  | stay => exact p
  | push _ m f ih => exact .push ih m f

theorem member : x∈boards C ↔ ∃ k, (x,k)∈C := by
  constructor
  · intro h
    obtain ⟨⟨u,k⟩,m,e⟩ := List.mem_map.mp h
    change u=x at e
    exact ⟨k,e ▸ m⟩
  rintro ⟨k,m⟩
  exact List.mem_map.mpr ⟨_,m,rfl⟩

def Correct (s : Normal n) (C : Log n) :=
  ∀ x k, (x,k)∈C → Exact (RealEdge n) s x k

theorem Generated.walk (h : Generated s C x k) (c : Correct s C) : Walk (RealEdge n) s k x := by
  rcases h with ⟨rfl,rfl⟩|⟨y,l,m,e,rfl⟩
  · exact .root
  exact .snoc (c y l m).1 e

theorem cut (c : Correct s C) (p : Walk (RealEdge n) s k x) (off : x∉boards C) :
    ∃ y l, Pending s C y l ∧ l≤k := by
  induction p with
  | root => exact ⟨s,0,⟨off,.inl ⟨rfl,rfl⟩⟩,Nat.le_refl _⟩
  | @snoc k u v prior e ih =>
    by_cases seen : u∈boards C
    · obtain ⟨l,m⟩ := member.mp seen
      exact ⟨v,l+1,⟨off,.inr ⟨u,l,m,e,rfl⟩⟩,Nat.succ_le_succ ((c u l m).2 _ prior)⟩
    obtain ⟨y,l,p,h⟩ := ih seen
    exact ⟨y,l,p,by omega⟩

theorem covered (c : Correct s C) (p : Walk (RealEdge n) s k x)
    (pick : Pick s C y l) (less : k<l) : x∈boards C := by
  apply Classical.byContradiction
  intro off
  obtain ⟨z,j,h,le⟩ := cut c p off
  have := pick.2 _ _ h
  omega

theorem Run.correct (p : Run s [] C) : Correct s C := by
  induction p with
  | stay => intro _ _ h; contradiction
  | @push D y l _ _ pick ih =>
    intro x k m
    rcases List.mem_cons.mp m with eq|prior
    · have a : x=y := congrArg Prod.fst eq
      have b : k=l := congrArg Prod.snd eq
      subst x k
      exact ⟨pick.1.2.walk ih,fun _ h => Nat.le_of_not_lt (fun lt => pick.1.1 (covered ih h pick lt))⟩
    exact ih _ _ prior

theorem Run.clean (p : Run s [] C) : Distinct (boards C) := by
  induction p with
  | stay => trivial
  | push _ _ first ih => exact ⟨first.1.1,ih⟩


theorem frontier (p : Run s [] C) (more : ¬Done s C) (first : First n s r) :
    ∃ y l, Pending s C y l ∧ l<r := by
  obtain ⟨u,v,k,eq,path,edge,_,drop⟩ := first.last
  have off : u∉boards C := by
    intro closed
    obtain ⟨j,m⟩ := member.mp closed
    exact more ⟨v,j+1,.inr ⟨u,j,m,edge,rfl⟩,by omega⟩
  obtain ⟨y,l,openY,le⟩ := cut p.correct path off
  exact ⟨y,l,openY,by omega⟩

theorem Run.early (p : Run s [] C) (first : First n s r) : ∀ x k, (x,k)∈C → k<r := by
  induction p with
  | stay => intro _ _ m; contradiction
  | push p more pick ih =>
    intro x k m
    rcases List.mem_cons.mp m with eq|prior
    · obtain ⟨y,l,h,lt⟩ := frontier p more first
      have a := pick.2 _ _ h
      have b := congrArg Prod.snd eq
      dsimp only at b
      omega
    exact ih _ _ prior

theorem Run.bound (p : Run s [] C) (first : First n s r) : C.length≤4^r := by
  have low : (boards C).length≤4^r := by
    apply count (s:=s) p.clean
    intro v m
    obtain ⟨l,h⟩ := member.mp m
    exact ⟨l,p.early first _ _ h,(p.correct _ _ h).1⟩
  simpa [boards] using low

theorem Run.layers (p : Run s [] C) (path : Walk (RealEdge n) s k x)
    (later : (y,l)∈C) (lt : k<l) : x∈boards C := by
  induction p with
  | stay => contradiction
  | push p _ pick ih =>
    rcases List.mem_cons.mp later with eq|prior
    · have a := congrArg Prod.snd eq
      dsimp only at a
      exact List.mem_cons.mpr (.inr (covered p.correct path pick (by omega)))
    exact List.mem_cons.mpr (.inr (ih prior))

theorem Run.covers (p : Run s [] C) (first : First n s r) (done : Done s C)
    (path : Walk (RealEdge n) s k x) (small : k+1<r) : x∈boards C := by
  obtain ⟨y,l,g,low⟩ := done
  have actual := g.walk p.correct
  have le : r≤l := first.small ⟨y,l,Nat.le_refl _,actual,low⟩
  rcases g with ⟨_,e⟩|⟨z,j,m,_,e⟩
  · omega
  exact p.layers path m (by omega)

#print axioms Run.correct
#print axioms Run.bound
#print axioms Run.covers
end Geo.Basin.Breadth
