-- SPDX-License-Identifier: MIT
-- 当上游使用显式折线表时，不需要先估计线号上界。逐条检查该片的折线即可。
import TileChart
import TileLookup
namespace Tiles.Map
open TileCharge Coarse
variable {a : Map} {m : Int} {P i j : Nat} {Q : Bool → Nat} {x y : Cell}
  {charts : Cell → Chart}

def chartRead (a : Map) (charts : Cell → Chart) : Reader :=
  fun b p q j => (charts b).lines.any (fun t =>
    decide (a.label b t.num=j) && inkTest t.start t.tail p q)

def UsesCharts (a : Map) (charts : Cell → Chart) :=
  ∀ b i p q, a.Touch b i p q ↔ (charts b).line i p q

theorem chart_read (c : a.UsesCharts charts) : a.Reads (a.chartRead charts) := by
  intro b p q j
  simp only [chartRead,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,ink_ok]
  constructor
  · rintro ⟨t,u,name,e⟩
    exact ⟨_,(c _ _ _ _).mpr ⟨t,u,rfl,e⟩,name⟩
  rintro ⟨i,t,name⟩
  obtain ⟨l,v,rfl,k⟩ := (c _ _ _ _).mp t
  exact ⟨l,v,name,k⟩

theorem chart_query (h : a.Verified m P Q) (c : a.UsesCharts charts) :
    a.query (a.chartRead charts) P x y j=true ↔ (a.drawing P).At x y j :=
  query_ok h (chart_read c)

#print axioms chart_query
end Tiles.Map

