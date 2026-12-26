-- SPDX-License-Identifier: MIT
-- 沿直线对曼哈顿长度作归纳，将逐牌闭式解释为合法实盘路径。
import GeoLineJoin
import GeoStep
set_option maxHeartbeats 900000
open ClearRows Parking OptimalSearch
namespace Geo
variable {n : Nat} {a b : XY} {r x y t : Int}

theorem shorter (ha : InBoard n a) (hb : InBoard n b)
    (h : a.1=b.1 ∨ a.2=b.2) (ne : a≠b) :
    ∃ c, InBoard n c ∧ (a.1=c.1 ∨ a.2=c.2) ∧ Adj c b ∧
      md a c+1=md a b ∧ compose (line a c) (line c b)=line a b := by
  obtain ⟨u,x⟩ := a
  obtain ⟨v,y⟩ := b
  simp only [InBoard,Prod.mk.injEq] at ha hb h ne
  have diff : ¬ (u=v ∧ x=y) := fun w => ne (Prod.ext w.1 w.2)
  rcases h with rfl|rfl
  · by_cases lt : x<y
    · refine ⟨(u,y-1),?_,.inl rfl,?_,?_,join_right (by omega) (by omega)⟩
      all_goals simp [InBoard,Adj,md] <;> omega
    refine ⟨(u,y+1),?_,.inl rfl,?_,?_,join_left (by omega) (by omega)⟩
    all_goals simp [InBoard,Adj,md] <;> omega
  by_cases lt : u<v
  · refine ⟨(v-1,x),?_,.inr rfl,?_,?_,join_down (by omega) (by omega)⟩
    all_goals simp [InBoard,Adj,md] <;> omega
  refine ⟨(v+1,x),?_,.inr rfl,?_,?_,join_up (by omega) (by omega)⟩
  all_goals simp [InBoard,Adj,md] <;> omega

theorem line_between (ha : InBoard n a) (hb : InBoard n b)
    (h : a.1=b.1 ∨ a.2=b.2) : Sound n a b (line a b) := by
  generalize e : md a b = k
  induction k generalizing b with
  | zero =>
    have eq : a=b := by
      unfold md at e
      exact Prod.ext (by omega) (by omega)
    rw [eq,line_same]
    exact @sound_unit n b
  | succ k ih =>
    have ne : a≠b := by
      rintro rfl
      simp [md] at e
    obtain ⟨c,hc,align,last,dl,split⟩ := shorter ha hb h ne
    rw [←split]
    exact @Sound.join n a c b (line a c) (line c b) (@ih c hc align (by omega))
      (@sound_step n c b hb last)

theorem sound_line (hb : InBoard n b) (h : a.1=b.1 ∨ a.2=b.2) :
    Sound n a b (line a b) := by
  intro T l clean all s ok start
  have ha : InBoard n a := start ▸ ok.1.blank
  exact line_between ha hb h l clean all s ok start

end Geo
#print axioms Geo.sound_line
