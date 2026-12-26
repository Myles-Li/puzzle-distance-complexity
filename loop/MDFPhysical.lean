-- SPDX-License-Identifier: MIT
-- 原始公式至同一格点盘的局部行程表。从任意保底位为零的合法轨迹恢复赋值。
import MDFGrid
import MDCallInstalled
namespace MDFlow.Input.Local
open MDCalls MDVisit
variable (cs : Raw)

-- 缩短有限类型的实例搜索路径，仍使用各分量的可执行相等判定。
local instance tapEq : DecidableEq (T cs) := inferInstance
local instance clockEq : DecidableEq (C cs) := inferInstance

abbrev Transcript := Calls (T cs) (C cs) (Grid.crossings cs)
abbrev Unit := Node (T cs) (C cs) (Grid.crossings cs)
def script (v : Int → Bool) : Transcript cs := build (controls cs v) (Grid.play cs v)
def fallback : Transcript cs := build (modes cs) (Grid.rescue cs)
def extract (r : Transcript cs) := Input.read cs (MDCalls.read (net cs).guard r)
def tiles := printing (net cs)
def site (g : Unit cs) := mounted (net cs).guard (fixtures (net cs)) g

def Tight (r : Transcript cs) : Prop :=
  Run (Grid.split cs).next none r ∧ Matched r ∧
    ∀ g, Legal (site cs g) (localWord (Grid.grid cs) g r)

def Relaxed (r : Transcript cs) : Prop :=
  Run (Grid.split cs).next none r ∧ Matched r ∧
    ∀ g, Works (Grid.grid cs) (net cs).guard (fixtures (net cs)) true r g

theorem equivalent (h : Three cs) : (∃ r,Tight cs r) ↔ Sat cs :=
  (MDCalls.possible (installed (net cs))).trans (Grid.tight cs h)

theorem forward (h : Three cs) {v : Int → Bool} (a : Holds cs v) :
    Tight cs (script cs v) := by
  obtain ⟨d,b⟩ := Grid.forward cs h a
  obtain ⟨u,t,k⟩ := MDCalls.forward (installed (net cs)) d
  refine ⟨u,t,fun g => ?_⟩
  have q := k g
  rw [b] at q
  exact q

theorem backup : Relaxed cs (fallback cs) := by
  obtain ⟨d,b⟩ := Grid.fallback cs
  obtain ⟨u,t,k⟩ := MDCalls.forward (installed (net cs)) d
  rw [b] at k
  exact ⟨u,t,k⟩

theorem backward {r : Transcript cs} (d : Tight cs r) :
    Holds cs (extract cs r) := by
  obtain ⟨a,b,k⟩ := d
  obtain ⟨f,e,_⟩ := MDCalls.decode (installed (net cs)) a b k
  exact Grid.backward cs e f

theorem reconstruct (h : Three cs) {v : Int → Bool} (a : Holds cs v)
    (x : Int) (m : x∈names cs) : extract cs (script cs v) x=v x := by
  unfold extract script
  rw [read_back (Grid.forward cs h a).1]
  exact read_controls v x m

theorem length {r : Transcript cs} (d : Tight cs r) :
    r.length+1=width cs+2*Grid.count cs := by
  obtain ⟨a,b,k⟩ := d
  obtain ⟨_,e,_⟩ := MDCalls.decode (installed (net cs)) a b k
  simpa only [List.length_map] using (Grid.lengths cs e).1

theorem known_length : (fallback cs).length+1=width cs+2*Grid.count cs := by
  rw [fallback,build,List.length_map]
  exact (Grid.lengths cs (Grid.fallback cs).1).1

theorem stock : MDJoin.BoardOK (Grid.grid cs).n (tiles cs) ∧
    ∀ x a, (x,a)∈tiles cs → md x a≤2 :=
  ⟨printed (net cs),printed_short (net cs)⟩

theorem compiled (h : Three cs) :
    (Grid.grid cs).n≤3672*cs.length+1755 ∧
    MDJoin.BoardOK (Grid.grid cs).n (tiles cs) ∧
    (∀ x a, (x,a)∈tiles cs → md x a≤2) ∧
    ((∃ r,Tight cs r) ↔ Sat cs) ∧
    Relaxed cs (fallback cs) ∧
    (fallback cs).length+1=width cs+2*Grid.count cs :=
  ⟨(Grid.provision cs h).2.1,(stock cs).1,(stock cs).2,equivalent cs h,
    backup cs,known_length cs⟩

#print axioms forward
#print axioms backward
#print axioms reconstruct
#print axioms compiled
end MDFlow.Input.Local
