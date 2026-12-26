-- SPDX-License-Identifier: MIT
import HammingGame
import BoardWalk

/-! 把一般逻辑结论装到单空格真实坐标移动。id 是行序目标，β 同时是目标空格位置
    和代表空格的标签。ordinary 允许输入空格在任意格，physical 是闭合路径子族。 -/
namespace PuzzleLogic
open Physical SwitchCost

variable {n s m K : Nat} {Y : Type} {β : Pos n}

def physical (β : Pos n) : Rules (Board n) (List (Pos n)) :=
  ⟨fun A qs => Walk β A β qs id β,List.length⟩

def ordinary (β : Pos n) : Rules (Board n) (List (Pos n)) :=
  ⟨fun A qs => ∃ p, Walk β A p qs id β,List.length⟩

theorem reversePath {p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) : ∃ rs, Walk β B r rs A p ∧ rs.length=qs.length := by
  obtain ⟨rs,good,e,_⟩ := h.reverse
  exact ⟨rs,good,by simpa using congrArg List.length e⟩

theorem permId {V : Type} : Perm (@id V) := ⟨fun _ _ h => h,fun y => ⟨y,rfl⟩⟩

theorem mappedSwap (A : Board n) (p q i : Pos n) :
    trade A p q i=A (trade id p q i) := by
  unfold trade
  split
  · rfl
  split <;> rfl

theorem swapLeft (p q i : Pos n) : trade id p q (trade id q p i)=i := by
  rw [←mappedSwap (trade id p q) q p i,trade_back]
  rfl

theorem Perm.slide {A : Board n} (h : Perm A) (p q : Pos n) : Perm (trade A p q) := by
  constructor
  · intro i j t
    rw [mappedSwap A p q i,mappedSwap A p q j] at t
    have e := congrArg (trade id q p) (h.1 _ _ t)
    rwa [swapLeft,swapLeft] at e
  intro v
  obtain ⟨i,e⟩ := h.2 v
  exact ⟨trade id q p i, by rw [mappedSwap,swapLeft,e]⟩

theorem walkPerm {p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) (good : Perm B) : Perm A := by
  induction h with
  | stop _ => exact good
  | @step A _ p q _ _ _ _ _ ih =>
    have h' := (ih good).slide q p
    rwa [trade_back] at h'

theorem walkStarts {p r : Pos n} {A B : Board n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) : A p=β := by
  cases h <;> assumption

theorem closedPerm {A : Board n} (h : Reach (physical β) A) : Perm A := by
  obtain ⟨w,ok⟩ := h
  exact walkPerm (show Walk β A β w id β from ok) permId

theorem closedHole {A : Board n} (h : Reach (physical β) A) : A β=β := by
  obtain ⟨w,ok⟩ := h
  exact walkStarts (show Walk β A β w id β from ok)

theorem move_iff {A : Board n} (h : A β=β) (w : List (Pos n)) :
    (ordinary β).valid A w ↔ (physical β).valid A w := by
  constructor
  · rintro ⟨p,t⟩
    have e := (walkPerm t permId).1 _ _ ((walkStarts t).trans h.symm)
    subst p
    exact t
  exact fun t => ⟨β,t⟩

variable {R : Bits s → Y → Prop} {b : Bits s → Board n}

theorem Embed.ordinary (a : Embed (physical β) R K b) (h : Feasible R) :
    Embed (PuzzleLogic.ordinary β) R K b := by
  refine ⟨?_,?_⟩
  · intro z q y ok
    obtain ⟨w,v,e⟩ := a.make z q y ok
    exact ⟨w,⟨β,v⟩,e⟩
  intro z w ok cap
  exact a.read z w ((move_iff (closedHole (a.reach h z)) w).mp ok) cap

def Engine.ordinary (a : Engine (physical β) R K b) (h : Feasible R) :
    Engine (PuzzleLogic.ordinary β) R K b where
  encode := a.encode
  decode := a.decode
  legal z q y t := ⟨⟨β,(a.legal z q y t).1⟩,(a.legal z q y t).2⟩
  bound z w ok cap := a.bound z w ((move_iff (closedHole (a.embed.reach h z)) w).mp ok) cap

theorem physicalCube {T : Bits (s+m) → Y → Prop} {d : Bits (s+m) → Board n}
    (a : Embed (physical β) T K d) (h : Feasible T) (g : Gates d) (suffix : Bits m) :
    Cube (fun x : Bits s => d (cat x suffix)) (candidates d suffix) :=
  g.cube suffix (fun _ => closedPerm (a.reach h _))

theorem physicalAll {T : Bits (s+m) → Y → Prop} {d : Bits (s+m) → Board n}
    (a : Embed (physical β) T K d) (h : Feasible T) (g : Gates d) (suffix : Bits m) :
    Number (candidates d suffix) (2^s) ∧
    ∀ A, candidates d suffix A → Reach (ordinary β) A ∧ A β=β := by
  have cube := physicalCube a h g suffix
  refine ⟨cube.countAll,?_⟩
  intro A c
  obtain ⟨x,rfl⟩ := cube.onto _ c
  exact ⟨(a.ordinary h).reach h _,closedHole (a.reach h _)⟩

theorem boardSafe {d : Bits (s+1) → Board n}
    (a : Embed (physical β) (safe R) K d) (g : Gates d) (dummy : Y) :
    let C := candidates d zero1
    (WorstLE (ordinary β) C K ↔ ∀ x, ∃ y, R x y) ∧
    (¬WorstLE (ordinary β) C K ↔ ∃ x, ∀ y, ¬R x y) ∧
    (Worst (ordinary β) C K ↔ ∀ x, ∃ y, R x y) ∧
    (Worst (ordinary β) C (K+2) ↔ ∃ x, ∀ y, ¬R x y) ∧
    Number C (2^s) ∧
    ∀ A, C A → Reach (ordinary β) A ∧ A β=β := by
  have h := safeFeasible R dummy
  have cube := physicalCube a h g zero1
  have e := a.ordinary h
  obtain ⟨u,v⟩ := safeWorst e dummy cube
  obtain ⟨x,y⟩ := safeValues e dummy cube
  exact ⟨u,v,x,y,physicalAll a h g zero1⟩

theorem boardCount {d : Bits (s+1) → Board n}
    (a : Embed (physical β) (safe R) K d) (g : Gates d) (dummy : Y) (k : Nat) :
    let C := candidates d zero1
    (Number (fun p => C p ∧ Reach (ordinary β) p ∧ Within (ordinary β) p K) k ↔
      Number (fun x => ∃ y, R x y) k) ∧
    (Number (fun p => C p ∧ Reach (ordinary β) p ∧ ¬Within (ordinary β) p K) k ↔
      Number (fun x => ¬∃ y, R x y) k) := by
  have h := safeFeasible R dummy
  exact safeCounts (a.ordinary h) dummy (physicalCube a h g zero1) k

theorem boardMaxMin {cost : Bits s → Y → Nat} {d : Bits (InputSize s m) → Board n}
    (a : Embed (physical β) (matrix m R cost) K d) (g : Gates d)
    (small : ∀ x y, R x y → cost x y ≤ m) (total : ∀ x, ∃ y, R x y)
    {v : Nat} (val : MaxMin R cost v) :
    Worst (ordinary β) (candidates d (zeros m)) (K+2*v) := by
  have h := matrix_feasible m cost total
  exact matrixValue (a.ordinary h) (physicalCube a h g (zeros m)) small total val

theorem boardD2 {t : Nat} {Z : Type} (A : Bits s → Y → Bool) (B : Bits t → Z → Bool)
    (dummy : Y × Z) {d : Bits (InputSize (s+(s+t)) 2) → Board n}
    (a : Embed (physical β) (matrix 2 free (d2Cost A B)) K d) (g : Gates d) :
    Worst (ordinary β) (candidates d (zeros 2)) (K+2) ↔ AllYes A ∧ ¬AllYes B := by
  have h := matrix_feasible 2 (d2Cost A B)
    (H:=free) (fun _ => ⟨(dummy.1,dummy),trivial⟩)
  exact d2Exact A B dummy (a.ordinary h) (physicalCube a h g (zeros 2))

#print axioms reversePath
#print axioms walkPerm
#print axioms move_iff
#print axioms Embed.ordinary
#print axioms Engine.ordinary
#print axioms physicalCube
#print axioms physicalAll
#print axioms boardSafe
#print axioms boardCount
#print axioms boardMaxMin
#print axioms boardD2
end PuzzleLogic
