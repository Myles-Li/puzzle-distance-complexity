-- 每一对相邻横步之间都必须沿最短竖直段连接。零到首点、末点回零亦然。
import LoopRepeated
namespace LoopLock.Normal
open LoopLock.Sharp Step

def Vertical (v : Word) : Prop := ∀ i d, H i d ∉ v

def Straight (n : Int) (x y : Int → Int) (v : Word) : Prop :=
  Vertical v ∧ ∀ c, 0≤c → c<n →
    x c + vy n c v=y c ∧ cost n c v=norm (x c-y c)

inductive Canonical (n : Int) (rows : List Int) (x : Int → Int → Int) :
    (Int → Int) → Word → Prop where
  | finish {v y} : Straight n y zeroVec v → Canonical n rows x y v
  | follow {v y r w} : r ∈ rows → Straight n y (x r) v →
      Canonical n rows x (x r) w → Canonical n rows x y (v++H r true::w)

structure Exact (n : Int) (rows : List Int) (x : Int → Int → Int)
    (y : Int → Int) (w : Word) : Prop where
  positive : ∀ i d, H i d ∈ w → i ∈ rows ∧ d=true
  reads : ∀ c, 0≤c → c<n → Reads n c (fun r => x r c) rows (y c) w
  net : ∀ c, 0≤c → c<n → y c+vy n c w=0
  costEq : ∀ c, 0≤c → c<n → cost n c w=trip (fun r => x r c) (y c) (scan rows w)

variable {n : Int} {x : Int → Int → Int} {rows : List Int} {w v : Word} {y : Int → Int}

theorem no_read (a : Vertical v) (rows : List Int) : scan rows v=[] := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    cases s with
    | H i d => exact False.elim (a i d (List.mem_cons_self _ _))
    | V j d => exact ih (fun i d m => a i d (List.mem_cons.mpr (Or.inr m)))

theorem initial_split (w : Word) :
    Vertical w ∨ ∃ v i d u, w=v++H i d::u ∧ Vertical v := by
  induction w with
  | nil => exact Or.inl (by simp [Vertical])
  | cons s w ih =>
    cases s with
    | H i d => exact Or.inr ⟨[],i,d,w,rfl,by simp [Vertical]⟩
    | V c d =>
      rcases ih with a|⟨v,i,t,u,e,k⟩
      · exact Or.inl (fun i b m => a i b ((List.mem_cons.mp m).resolve_left (by simp)))
      · refine Or.inr ⟨V c d::v,i,t,u,?_,?_⟩
        · rw [e,List.cons_append]
        · exact fun i b m => k i b ((List.mem_cons.mp m).resolve_left (by simp))

theorem Exact.split {r : Int} (e : Exact n rows x y (v++H r true::w))
    (vertical : Vertical v) (m : r ∈ rows) :
    Straight n y (x r) v ∧ Exact n rows x (x r) w := by
  have start : ∀ c, 0≤c → c<n → y c + vy n c v=x r c :=
    fun c l h => e.reads c l h v r w rfl m
  have z : ∀ c, 0≤c → c<n → x r c+vy n c w=0 := by
    intro c l h
    have t := e.net c l h
    rw [vy_append,vy] at t
    change y c+(vy n c v+(0+vy n c w))=0 at t
    have := start c l h
    omega
  have rest : ∀ c, 0≤c → c<n → Reads n c (fun i => x i c) rows (x r c) w := by
    intro c l h a i b eq hi
    have t := e.reads c l h (v++H r true::a) i b (by rw [List.append_assoc,eq]; rfl) hi
    rw [vy_append,vy] at t
    change y c+(vy n c v+(0+vy n c a))=x i c at t
    change x r c+vy n c a=x i c
    have := start c l h
    omega
  have costs : ∀ c, 0≤c → c<n →
      cost n c v=norm (y c-x r c) ∧ cost n c w=trip (fun i => x i c) (x r c) (scan rows w) := by
    intro c l h
    have u := e.costEq c l h
    rw [cost_append,cost,scan_join,no_read vertical,List.nil_append,scan,if_pos m,trip] at u
    change cost n c v+(0+cost n c w)=norm (y c-x r c)+
      trip (fun i => x i c) (x r c) (scan rows w) at u
    have lo := trip_cheap (rest c l h) (z c l h)
    have k := start c l h
    have b := vy_bound n c v
    have a : norm (y c-x r c) ≤ cost n c v := by unfold norm; split <;> omega
    omega
  exact ⟨⟨vertical,fun c l h => ⟨start c l h,(costs c l h).1⟩⟩,
    fun i d t => e.positive i d (mem_cat.mpr (Or.inr (List.mem_cons.mpr (Or.inr t)))),
    rest,z,fun c l h => (costs c l h).2⟩

theorem Exact.shape (e : Exact n rows x y w) : Canonical n rows x y w := by
  have aux : ∀ k : Nat, ∀ v z, v.length=k → Exact n rows x z v → Canonical n rows x z v := by
    intro k
    induction k using Nat.strongInductionOn with
    | ind k ih =>
      intro v z h t
      rcases initial_split v with a|⟨u,i,d,b,eq,p⟩
      · apply Canonical.finish
        refine ⟨a,?_⟩
        intro c l r
        have m := t.costEq c l r
        rw [no_read a,trip] at m
        exact ⟨t.net c l r,by simpa [zeroVec] using m⟩
      · subst v
        obtain ⟨m,positive⟩ := t.positive i d (mem_cat.mpr (Or.inr (List.mem_cons_self _ _)))
        subst d
        obtain ⟨first,tail⟩ := t.split p m
        refine Canonical.follow m first (ih b.length ?_ b (x i) rfl tail)
        rw [List.length_append,List.length_cons] at h
        omega
  exact aux w.length w y rfl e

#print axioms Exact.shape
end LoopLock.Normal
