-- SPDX-License-Identifier: MIT
-- 同向两段拼接时，每块牌至多一次计费，故逐牌相等。
import GeoSegment
set_option maxHeartbeats 900000
open ClearRows Parking OptimalSearch
namespace Geo
variable {n : Nat} {a b : XY} {r x y t : Int}

theorem join_right (h : x≤y) (g : y≤t) :
    compose (line (r,x) (r,y)) (line (r,y) (r,t)) = line (r,x) (r,t) := by
  funext z
  simp only [compose,line_right h,line_right g,line_right (Int.le_trans h g)]
  split <;> simp only
  all_goals repeat' first | rfl | omega | split

theorem join_left (h : y≤x) (g : t≤y) :
    compose (line (r,x) (r,y)) (line (r,y) (r,t)) = line (r,x) (r,t) := by
  funext z
  simp only [compose,line_left h,line_left g,line_left (Int.le_trans g h)]
  split <;> simp only
  all_goals repeat' first | rfl | omega | split

theorem join_down (h : x≤y) (g : y≤t) :
    compose (line (x,r) (y,r)) (line (y,r) (t,r)) = line (x,r) (t,r) := by
  funext z
  simp only [compose,line_down h,line_down g,line_down (Int.le_trans h g)]
  split <;> simp only
  all_goals repeat' first | rfl | omega | split

theorem join_up (h : y≤x) (g : t≤y) :
    compose (line (x,r) (y,r)) (line (y,r) (t,r)) = line (x,r) (t,r) := by
  funext z
  simp only [compose,line_up h,line_up g,line_up (Int.le_trans g h)]
  split <;> simp only
  all_goals repeat' first | rfl | omega | split

end Geo
#print axioms Geo.join_right
#print axioms Geo.join_left
#print axioms Geo.join_down
#print axioms Geo.join_up
