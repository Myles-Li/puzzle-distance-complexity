-- SPDX-License-Identifier: MIT
-- 接入 DirectedTRVB 的纯图数据。拆根方向 b 保留为参数，两种编号均可使用。
import TileDegrees
import TileRanks
import PipeEndpoints
namespace TileNet
open DirectedTRVB

variable {W : Type} [DecidableEq W] {e : Enum W} {d : Digraph W} {b : Bool}
  {a : Tiles.Map} {I : Type} {marks : I → Edge W} {j : I}

def graph (e : Enum W) (d : Digraph W) (b : Bool) := net e d b (fun _ => 0)

-- 未平移局部四臂只须覆盖全部图端口，不要求顺序相同。真实交口恰为图中编号。
structure Layout (e : Enum W) (d : Digraph W) (b : Bool) (a : Tiles.Map) : Prop where
  real : ∀ v, a.real v ↔ DirectedTRVB.real e v
  covers : ∀ h, Junction.within ((graph e d b).legs (idHub e h))
    (a.hub (idHub e h)).ids

theorem layout_of_equal (cost : Nat → Nat) (real : ∀ v, a.real v ↔ DirectedTRVB.real e v)
    (same : ∀ h j, j∈(a.hub (idHub e h)).ids ↔ j∈(net e d b cost).legs (idHub e h)) :
    Layout e d b a :=
  ⟨real,fun h j t => (same h j).mpr t⟩

theorem Layout.graph_ok (l : Layout e d b a) : a.Graph P Q (graph e d b) := by
  apply Tiles.Map.Graph.of_subset
  · intro v
    exact (l.real v).trans ⟨leg_count e d b _, legal e d (physicalPipe e b) _ v⟩
  · exact fun v h => leg_distinct e d b _ ((l.real v).mp h)
  · intro v h
    obtain ⟨x,rfl⟩ := (l.real v).mp h
    exact l.covers x
  · exact fun v _ h => identify e d b _ ((l.real v).mp h)
  · exact fun _ _ => rfl
  · exact fun v h => joint e d b _ ((l.real v).mp h)

theorem Layout.named (l : Layout e d b a) :
    ∀ v, a.real v → Junction.within ((graph e d b).legs v) (ids e) :=
  fun v h _ mem => legs_in e d b _ ((l.real v).mp h) mem

theorem Layout.live (l : Layout e d b a) (h : Hub W) : a.real (idHub e h) :=
  (l.real _).mpr ⟨h,rfl⟩

-- 两端表自动给出全部标记管的出现位置，不再假设其唯一端点。
theorem pin_pair (e : Enum W) (d : Digraph W) (b : Bool) (marks : I → Edge W)
    (j : I) (v : Nat) :
    tagPipe e marks j ∈ (graph e d b).legs v ↔
      v = tagged e marks (j,false) ∨ v = tagged e marks (j,true) := by
  have t := exactly_two e d b (fun _ => 0) (t:=.direct (marks j).1 true)
    (by simp [cut]) v
  change label e (.direct (marks j).1 true) ∈ (net e d b (fun _ => 0)).legs v ↔ _
  rw [t]
  cases eq : marks j with
  | mk w s => cases s <;> simp [ends,port,tagged,Marked.pins,eq,Marked.partner,or_comm]

theorem opposite (e : Enum W) (marks : I → Edge W) (j : I) :
    tagged e marks (j,false) ≠ tagged e marks (j,true) := by
  intro eq
  have h := Hub.arc.inj (hub_inj e eq)
  cases g : marks j with
  | mk w s => cases s <;> simp [Marked.pins,g,Marked.partner] at h

theorem Layout.endpoints (l : Layout e d b a) (marks : I → Edge W) (j : I) :
    a.Endpoints (graph e d b) (tagPipe e marks j)
      (tagged e marks (j,false)) (tagged e marks (j,true)) :=
  ⟨l.live _,l.live _,opposite e marks j,(pin_pair e d b marks j _).mpr (Or.inl rfl),
    (pin_pair e d b marks j _).mpr (Or.inr rfl),
    fun v _ => (pin_pair e d b marks j v).mp⟩

#print axioms Layout.graph_ok
#print axioms Layout.named
#print axioms Layout.endpoints
end TileNet

