-- SPDX-License-Identifier: MIT
-- 24p 的可解局面计数。固定空格时用两次换位变更数字块排列，
-- 改变空格的位置时统一采用同一条可逆的移动序列。
import CoverCount
import models.HalfTurn

namespace Coverage
open SlideCore Freight SharedLine SharedGrid

-- 一条给定的空格路径适用于任意数字排列。逐步抵消路径上的换位，
-- 可知不同初始排列沿相同路径行进后仍互不相同。
private theorem replay {n k : Nat} {A B : Board} {s t : Cell}
    (r : Run n A B s t k) :
    ∃ F : Board → Board, (∀ X, Run n X (F X) s t k) ∧
        ∀ X Y, F X = F Y → X = Y := by
  induction r with
  | stop hs => exact ⟨id, fun _ => .stop hs, fun _ _ h => h⟩
  | @step _ _ s u _ _ hs hu adj _ ih =>
    obtain ⟨F,hF,inj⟩ := ih
    refine ⟨fun X => F (swap s u X), fun _ => .step hs hu adj (hF _), ?_⟩
    intro X Y e
    have eq := congrArg (swap s u) (inj (swap s u X) (swap s u Y) e)
    simpa only [swap_twice] using eq

private theorem corner_in : inside 5 (corner 5) := ⟨by decide, by decide⟩

private theorem fixed_route (i : Fin 25) :
    ∃ F : Board → Board,
        (∀ X, SlideCore.Solvable 5 X (corner 5) →
          SlideCore.Solvable 5 (F X) (square 5 i)) ∧
        ∀ X Y, F X = F Y → X = Y := by
  have h : inside 5 (square 5 i) := square_inside i.isLt
  obtain ⟨_,r⟩ := walk_to corner_in h (dist_cap corner_in h) id
  obtain ⟨F,hF,inj⟩ := replay r
  refine ⟨F, ?_, inj⟩
  intro X s
  obtain ⟨_,p⟩ := s
  exact ⟨_, (hF X).reverse.trans p⟩

-- 行优先编号 0 至 23 恰好避开右下角的空格。
private def pos (i : Fin 24) : Cell := square 5 i

private theorem pos_inside (i : Fin 24) : inside 5 (pos i) :=
  square_inside (Nat.lt_trans i.isLt (by decide))

private theorem pos_ne (i : Fin 24) : corner 5 ≠ pos i := by
  intro e
  have h := square_sep 5 24 i (by decide) (Nat.lt_trans i.isLt (by decide)) e
  exact (Nat.ne_of_lt i.isLt) h.symm

private theorem pos_inj (i j : Fin 24) (e : pos i = pos j) : i = j :=
  Fin.ext (square_sep 5 i j (Nat.lt_trans i.isLt (by decide))
    (Nat.lt_trans j.isLt (by decide)) e)

private theorem pos_diff {i j : Fin 24} (e : i ≠ j) : pos i ≠ pos j :=
  fun h => e (pos_inj i j h)

private def indices : List (Fin 24) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]

-- 首先交换 p 和 a，再交换 b 和 c。第二次换位不碰 p，
-- 所以原先位于 a 的数字块最终落在 p，空格仍在右下角。
private theorem fixed_blank :
    Many (fun X => SlideCore.Solvable 5 X (corner 5)) (count 24) := by
  let ok := fun X => SlideCore.Solvable 5 X (corner 5)
  have base : ok id := ⟨0, .stop corner_in⟩
  refine many ok (fun _ : Fin 24 => True) (fun X i => X (pos i))
    ?_ ?_ id base indices (by decide) (fun _ _ => trivial)
  · intro X hx p q _ _ eq
    obtain ⟨_,r⟩ := hx
    exact pos_inj p q ((of_sol r).inj _ _ (pos_inside p) (pos_inside q) eq)
  · intro X hx p a b c _ _ _ _ pa pb pc bc
    obtain ⟨_,r⟩ := hx
    have t := local_transport.2 X (Finishing.whole (n := 5) (by decide))
      (Finishing.here corner_in) (Finishing.here (pos_inside p))
      (Finishing.here (pos_inside a)) (Finishing.here (pos_inside b))
      (Finishing.here (pos_inside c)) (pos_ne p) (pos_ne a) (pos_ne b) (pos_ne c)
      (pos_diff pa) (pos_diff bc)
    refine ⟨_, ⟨_, t.reverse.trans r⟩, ?_, ?_⟩
    · exact (Lane.sw_away _ (pos_diff pb) (pos_diff pc)).trans (Lane.sw_left _ _ _)
    · intro q qp qa qb qc
      exact (Lane.sw_away _ (pos_diff qb) (pos_diff qc)).trans
        (Lane.sw_away _ (pos_diff qp) (pos_diff qa))

-- 用除以 25 的商选择固定空格时的局面，用余数选择空格终点。
-- 先从空格坐标恢复余数，再由同一路径的单射性恢复商。
theorem tileMany :
    Many (fun x : SlideCore.Board × SlideCore.Cell => SlideCore.Solvable 5 x.1 x.2)
      (count 25) := by
  obtain ⟨g,sol,inj⟩ := fixed_blank
  let F := fun i => Classical.choose (fixed_route i)
  have spec := fun i => Classical.choose_spec (fixed_route i)
  let digit : Nat → Fin 25 := fun x => ⟨x % 25, Nat.mod_lt x (by decide)⟩
  rw [show count 25 = 25 * count 24 from rfl]
  refine ⟨fun x => (F (digit x) (g (x / 25)), square 5 (digit x)), ?_, ?_⟩
  · intro x hx
    exact (spec (digit x)).1 _ (sol _ (Nat.div_lt_of_lt_mul hx))
  · intro x y hx hy eq
    have hi : digit x = digit y := Fin.ext
      (square_sep 5 _ _ (digit x).isLt (digit y).isLt (congrArg Prod.snd eq))
    have h := congrArg Prod.fst eq
    change F (digit x) (g (x / 25)) = F (digit y) (g (y / 25)) at h
    rw [← hi] at h
    have hq : x / 25 = y / 25 := inj _ _ (Nat.div_lt_of_lt_mul hx)
      (Nat.div_lt_of_lt_mul hy) ((spec (digit x)).2 _ _ h)
    have hr : x % 25 = y % 25 := congrArg Fin.val hi
    have hxy := Nat.div_add_mod x 25
    rw [hq, hr, Nat.div_add_mod] at hxy
    exact hxy.symm

#print axioms tileMany
end Coverage
