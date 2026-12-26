-- SPDX-License-Identifier: MIT
-- 从原始三文字公式构造实际方盘。保底解随网一起生成，不使用任何满足性预言机。
import MDOrdinary
import MDFGrid
import MDCallInstalled
namespace MDFlow.Input.Sharp
open MDCalls MDGrid MDScene MDVisit MDJoin Parking Belt.Reversed OptimalSearch
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable (cs : Raw)
local instance tapEq : DecidableEq (T cs) := inferInstance
local instance clockEq : DecidableEq (C cs) := inferInstance

def side := (layout (net cs)).n
def tiles := printing (net cs)
def start : Normal (side cs) := board (side cs) (tiles cs)
def budget := Geo.score (side cs) (start cs)
def feasible (k : Nat) := Walk (RealEdge (side cs)) (start cs) k (rowGoal (side cs))
def optimal (k : Nat) := Exact (RealEdge (side cs)) (start cs) (rowGoal (side cs)) k

theorem real : BoardOK (side cs) (tiles cs) := printed _
theorem filled : Filled (side cs) (start cs) := (real cs).solid
theorem corner_blank : (start cs).2=(↑(side cs),↑(side cs)) := rfl
theorem short (i) : Geo.weight (rowGoal (side cs)) (start cs) i ≤ 2 :=
  (real cs).short (printed_short (net cs)) i
theorem charge : budget cs=amount (tiles cs) := (real cs).score
theorem positive : 0<budget cs := by
  rw [charge,tiles,printing,shell_amount]
  omega

theorem backup :
    ∃ v, MDJoin.Follows (side cs) (start cs) v (rowGoal (side cs)) ∧ v.length=budget cs+2 := by
  have paid : WidePossible (Grid.split cs) (net cs).guard true :=
    ⟨_,_,Grid.fallback cs⟩
  obtain ⟨v,t,a,b,c,d⟩ := routine (units (net cs)) (ready _) (installed _)
    (installed_root (net cs)) paid
  exact ⟨v,(real cs).forward_word a b c,by rw [charge]; exact d⟩

theorem threshold (h : Three cs) : (∃ k,k≤budget cs ∧ feasible cs k) ↔ Sat cs := by
  rw [charge]
  exact (decision (units (net cs)) (ready _) (installed _)
    (installed_root (net cs))).trans (Grid.tight cs h)

theorem oddness {k : Nat} (p : feasible cs k) :
    ∃ r, k=budget cs+2*r := by
  rw [charge]
  exact (real cs).parity p

theorem upper : feasible cs (budget cs+2) := by
  obtain ⟨v,q,d⟩ := backup cs
  rw [←d]
  exact q.walk

theorem yes_iff (h : Three cs) : feasible cs (budget cs) ↔ Sat cs := by
  rw [←threshold cs h]
  constructor
  · exact fun p => ⟨_,Nat.le_refl _,p⟩
  rintro ⟨k,hk,q⟩
  obtain ⟨a,b⟩ := oddness cs q
  rw [show budget cs=k by omega]
  exact q

theorem exact_low (h : Three cs) : optimal cs (budget cs) ↔ Sat cs := by
  constructor
  · exact fun p => (yes_iff cs h).mp p.1
  intro sat
  refine ⟨(yes_iff cs h).mpr sat,?_⟩
  intro k p
  obtain ⟨r,eq⟩ := oddness cs p
  omega

theorem exact_high (h : Three cs) : optimal cs (budget cs+2) ↔ ¬Sat cs := by
  constructor
  · intro opt sat
    have lt := opt.2 _ ((yes_iff cs h).mpr sat)
    omega
  intro no
  refine ⟨upper cs,?_⟩
  intro k p
  have bad : ¬k≤budget cs := fun le => no ((threshold cs h).mp ⟨k,le,p⟩)
  obtain ⟨r,eq⟩ := oddness cs p
  omega

-- 不假设输入可满足，也不附加解的存在性和几何校验条件。
theorem reduction (h : Three cs) :
    side cs=1088*cs.join.length+408*cs.length+1755 ∧
    side cs≤3672*cs.length+1755 ∧
    Filled (side cs) (start cs) ∧
    (start cs).2=(↑(side cs),↑(side cs)) ∧
    0<budget cs ∧
    (∀ i, Geo.weight (rowGoal (side cs)) (start cs) i≤2) ∧
    (∃ v, MDJoin.Follows (side cs) (start cs) v (rowGoal (side cs)) ∧ v.length=budget cs+2) ∧
    (feasible cs (budget cs) ↔ Sat cs) ∧
    (optimal cs (budget cs) ↔ Sat cs) ∧
    (optimal cs (budget cs+2) ↔ ¬Sat cs) :=
  ⟨Grid.size cs,(Grid.provision cs h).2.1,filled cs,corner_blank cs,positive cs,
   short cs,backup cs,yes_iff cs h,exact_low cs h,exact_high cs h⟩

#print axioms threshold
#print axioms reduction
end MDFlow.Input.Sharp

