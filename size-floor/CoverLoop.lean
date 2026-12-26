-- SPDX-License-Identifier: MIT
-- 将二十五格的行优先编号与普通 Loopover 的可达性联系起来。
import CoverCount
import RectDiameter

namespace Coverage
open Rect Rect.P

-- 编号 i 对应第 i/5 行、第 i%5 列。
private def cell (i : Fin 25) : Grid 5 5 :=
  (⟨i.val/5,by omega⟩, ⟨i.val%5,Nat.mod_lt _ (by decide)⟩)

private theorem cell_inj (i j : Fin 25) (e : cell i = cell j) : i = j := by
  have r := congrArg (fun p : Grid 5 5 => p.1.val) e
  have c := congrArg (fun p : Grid 5 5 => p.2.val) e
  simp only [cell] at r c
  exact Fin.ext (by omega)

-- 置换从原位置指向现位置。若在定义域交换两对，须先把两对位置
-- 经当前置换送到值域，才能直接使用 Rect.Even.add。
private theorem swap_twice {p : Board 5 5} {a b c d : Grid 5 5}
    (hp : Even p) (ab : a ≠ b) (cd : c ≠ d) :
    Even (p * sw a b * sw c d) := by
  rw [sw_comm p a b,assoc,sw_comm p c d,← assoc]
  exact .add (fun h => ab (p.inj h)) (fun h => cd (p.inj h)) hp

-- 二十五个位置的值可以按首项分类。补偿换位与该项错开，允许 a 等于 b 或 c。
private def places : List (Fin 25) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24]

private theorem apart {i j : Fin 25} (h : i ≠ j) : cell i ≠ cell j :=
  fun e => h (cell_inj i j e)

private theorem distinct : Fresh places := by decide

private theorem manyEven : Many (fun x : Board 5 5 => Even x) (count 25) := by
  refine many (fun x : Board 5 5 => Even x) (fun _ : Fin 25 => True)
    (fun x j => x (cell j)) ?_ ?_ 1 Even.nil places distinct (fun _ _ => trivial)
  · intro x _ i j _ _ h
    exact cell_inj _ _ (x.inj h)
  · intro x hx p a b c _ _ _ _ pa pb pc bc
    refine ⟨_,swap_twice hx (apart pa) (apart bc),?_,?_⟩
    · simp only [mul_apply,sw_other (apart pb) (apart pc),sw_left]
    · intro q qp qa qb qc
      simp only [mul_apply,sw_other (apart qb) (apart qc),sw_other (apart qp) (apart qa)]

theorem loopMany : Many (fun p : Rect.Board 5 5 => Rect.Reachable p) (count 25) := by
  obtain ⟨f,h,inj⟩ := manyEven
  exact ⟨f,fun i hi => even_reach (by decide) (by decide) (h i hi),inj⟩

#print axioms loopMany
end Coverage
