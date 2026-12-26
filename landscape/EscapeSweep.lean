/-
SPDX-License-Identifier: MIT
强制爬山的单轮广度优先，分别处理新盘生成时就检查和按最小深度取出时才检查。
允许层内任意平局，按盘去重，无启发式剪枝。两者均只走到首次严格改善。
-/
import EscapeBreadth
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Exit
open Geo.Basin.Breadth
namespace Geo.Basin.EHC
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {C D E : Log n} {early : Bool}

inductive Sweep (early : Bool) (s : Normal n) (C : Log n) : Log n → Prop where
  | stay : Sweep early s C C
  | push {D : Log n} {y : Normal n} {k : Nat}
      (p : Sweep early s C D) (before : early=true → ¬Done s D)
      (pick : Pick s D y k) (wait : score n s≤score n y) :
      Sweep early s C ((y,k)::D)

def Stop (early : Bool) (s : Normal n) (C : Log n) (y : Normal n) (k : Nat) :=
  Generated s C y k ∧ score n y<score n s ∧ (early=false → Pick s C y k)

theorem Sweep.join (p : Sweep early s C D) (q : Sweep early s D E) : Sweep early s C E := by
  induction q with
  | stay => exact p
  | push _ b f w ih => exact .push ih b f w

theorem Sweep.correct (p : Sweep early s [] C) : Correct s C := by
  induction p with
  | stay => intro _ _ h; contradiction
  | @push D y l _ _ pick _ ih =>
    intro x k m
    rcases List.mem_cons.mp m with eq|prior
    · have a : x=y := congrArg Prod.fst eq
      have b : k=l := congrArg Prod.snd eq
      subst x k
      exact ⟨pick.1.2.walk ih,fun _ h => Nat.le_of_not_lt (fun lt => pick.1.1 (covered ih h pick lt))⟩
    exact ih _ _ prior

theorem Sweep.clean (p : Sweep early s [] C) : Distinct (boards C) := by
  induction p with
  | stay => trivial
  | push _ _ first _ ih => exact ⟨first.1.1,ih⟩

theorem Sweep.high (p : Sweep early s [] C) (mem : x∈boards C) : score n s≤score n x := by
  induction p with
  | stay => contradiction
  | push _ _ _ wait ih =>
    rcases List.mem_cons.mp mem with rfl|prior
    · exact wait
    exact ih prior

theorem Sweep.pending (p : Sweep early s [] C) (first : First n s r) :
    ∃ y j, Pending s C y j ∧ j≤r := by
  obtain ⟨x,path,better⟩ := first.1
  exact cut p.correct path (fun h => Nat.not_le_of_lt better (p.high h))

theorem Sweep.depth (p : Sweep early s [] C) (first : First n s r) :
    ∀ x k, (x,k)∈C → k≤r ∧ (early=true → k<r) := by
  induction p with
  | stay => intro _ _ h; contradiction
  | @push D y l p before pick _ ih =>
    intro x k mem
    rcases List.mem_cons.mp mem with eq|prior
    · have b : k=l := congrArg Prod.snd eq
      subst k
      obtain ⟨z,j,pending,le⟩ := p.pending first
      refine ⟨Nat.le_trans (pick.2 _ _ pending) le,?_⟩
      intro yes
      obtain ⟨u,v,d,len,path,edge,_,drop⟩ := first.last
      have off : u∉boards D := by
        intro closed
        obtain ⟨t,m⟩ := member.mp closed
        exact before yes ⟨v,t+1,.inr ⟨u,t,m,edge,rfl⟩,by omega⟩
      obtain ⟨w,h,openW,low⟩ := cut p.correct path off
      have := pick.2 _ _ openW
      omega
    exact ih _ _ prior

theorem Sweep.bound (p : Sweep early s [] C) (first : First n s r) : C.length≤4^(r+1) := by
  have low : (boards C).length≤4^(r+1) := by
    apply count (s:=s) p.clean
    intro v m
    obtain ⟨l,h⟩ := member.mp m
    exact ⟨l,Nat.lt_succ_of_le (p.depth first _ _ h).1,(p.correct _ _ h).1⟩
  simpa [boards] using low


theorem Sweep.complete (p : Sweep early s [] C) (first : First n s r) :
    ∃ D y k, Sweep early s C D ∧ Stop early s D y k := by
  generalize bound : 4^(r+1)-C.length=d
  induction d using Nat.strongInductionOn generalizing C with
  | ind d ih =>
    by_cases stop : ∃ y k, Stop early s C y k
    · obtain ⟨y,k,hit⟩ := stop
      exact ⟨C,y,k,.stay,hit⟩
    have before (yes : early=true) : ¬Done s C := by
      rintro ⟨y,k,g,low⟩
      exact stop ⟨y,k,g,low,fun no => by simp [yes] at no⟩
    obtain ⟨_,_,q,_⟩ := p.pending first
    obtain ⟨y,l,pick⟩ := prefer q
    have wait : score n s≤score n y :=
      Nat.le_of_not_lt (fun low => stop ⟨y,l,pick.1.2,low,fun _ => pick⟩)
    have next := p.push before pick wait
    have size := next.bound first
    rw [List.length_cons] at size
    have less : 4^(r+1)-((y,l)::C).length<d := by rw [List.length_cons];omega
    obtain ⟨E,z,k,run,halt⟩ := ih _ less next rfl
    exact ⟨E,z,k,(Sweep.push Sweep.stay before pick wait).join run,halt⟩

theorem Sweep.layers (p : Sweep early s [] C) (path : Walk (RealEdge n) s k x)
    (later : (y,l)∈C) (lt : k<l) : x∈boards C := by
  induction p with
  | stay => contradiction
  | push p _ pick _ ih =>
    rcases List.mem_cons.mp later with eq|prior
    · have a := congrArg Prod.snd eq
      dsimp only at a
      exact List.mem_cons.mpr (.inr (covered p.correct path pick (by omega)))
    exact List.mem_cons.mpr (.inr (ih prior))

theorem Sweep.covers (p : Sweep early s [] C) (first : First n s r) (done : Stop early s C y l)
    (path : Walk (RealEdge n) s k x) (small : k+1<r) : x∈boards C := by
  have actual := done.1.walk p.correct
  have le : r≤l := first.small ⟨y,l,Nat.le_refl _,actual,done.2.1⟩
  rcases done.1 with ⟨_,e⟩|⟨z,j,m,_,e⟩
  · omega
  exact p.layers path m (by omega)

theorem Sweep.result (p : Sweep early s [] C) (first : First n s r)
    (done : Stop early s C y k) :
    Walk (RealEdge n) s k y ∧ k=r ∧ score n y+1=score n s := by
  obtain ⟨g,better,mode⟩ := done
  have walk := g.walk p.correct
  have le : r≤k := first.small ⟨y,k,Nat.le_refl _,walk,better⟩
  have ge : k≤r := by
    by_cases yes : early=true
    · rcases g with ⟨_,e⟩|⟨z,j,m,_,e⟩
      · omega
      have := (p.depth first _ _ m).2 yes
      omega
    obtain ⟨_,_,pending,bound⟩ := p.pending first
    exact Nat.le_trans ((mode (by cases early <;> first | rfl | contradiction)).2 _ _ pending) bound
  refine ⟨walk,by omega,?_⟩
  cases walk with
  | root => omega
  | @snoc l x y prior edge =>
    have start := first.2 _ _ (by omega) prior
    have unit := score_step edge
    omega

#print axioms Sweep.result
#print axioms Sweep.complete
end Geo.Basin.EHC
