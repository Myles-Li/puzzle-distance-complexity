-- SPDX-License-Identifier: MIT
-- 五阶数字华容道：按来处和当前空格位置计算不立即折返的路径总数上界。
import CoverGrid
namespace Coverage.TileBounds
open SlideCore
-- 六种格子在旋转、反射下分别等价。先计算有向相邻格子的十二种情况。
inductive Tag where
  | a | b | c | d | e | f
open Tag
private structure Arc where
  ab : Nat
  ba : Nat
  bc : Nat
  bd : Nat
  cb : Nat
  ce : Nat
  db : Nat
  de : Nat
  ec : Nat
  ed : Nat
  ef : Nat
  fe : Nat
-- 记 ab 为已从 a 类格子移到 b 类后，还能到达的终点数上界。
-- 每项计入当前局面，再累加各个合法去向，扣掉立即折返的一项。
private def go (t : Arc) : Arc :=
  ⟨1 + 2*t.bc + t.bd, 1 + 3*t.ab, 1 + t.cb + 2*t.ce, 1 + 2*t.de,
   1 + t.ba + t.bc + t.bd, 1 + t.ed + t.ef, 1 + t.ba + 2*t.bc,
   1 + t.ec + t.ef, 1 + 2*t.cb + t.ce, 1 + t.db + t.de,
   1 + t.fe, 1 + t.ec + t.ed⟩
private def arc : Nat → Arc
  | 0 => ⟨1,1,1,1,1,1,1,1,1,1,1,1⟩
  | r+1 => go (arc r)
-- 根结点在每个相邻方向上都有选择，故不必扣掉任何方向。
private def limit (t : Arc) (x : Tag) : Nat :=
  match x with
  | a => 1 + 4*t.ab
  | b => 1 + t.ba + 2*t.bc + t.bd
  | c => 1 + 2*t.cb + 2*t.ce
  | d => 1 + t.db + 2*t.de
  | e => 1 + t.ec + t.ed + t.ef
  | f => 1 + 2*t.fe
private theorem maxval (x : Tag) : limit (arc 19) x ≤ 110135993 := by
  cases x <;> decide

-- 索引顺序为来处、当前处。非相邻类别对的值可以任定，取来处的全额
-- 使下面的代数不等式对所有类别对成立；实际相邻格不会落在这个分支。
private def directed (t : Arc) (u v : Tag) : Nat :=
  match u, v with
  | a, b => t.ab
  | b, a => t.ba
  | b, c => t.bc
  | b, d => t.bd
  | c, b => t.cb
  | c, e => t.ce
  | d, b => t.db
  | d, e => t.de
  | e, c => t.ec
  | e, d => t.ed
  | e, f => t.ef
  | f, e => t.fe
  | _, _ => limit t u

private theorem first (u v : Tag) : 1 ≤ directed (arc 0) u v := by
  cases u <;> cases v <;> decide

private theorem debit (t : Arc) (u v : Tag) :
    limit t v ≤ directed (go t) u v + directed t v u := by
  cases u <;> cases v <;> simp only [directed, limit, go] <;> omega

-- 到中央的距离平方依次为 0、1、2、4、5、8。
private def sq (i : Nat) : Nat := (i-2+(2-i))^2
private def tag (p : Cell) : Tag :=
  match sq p.1 + sq p.2 with
  | 0 => a
  | 1 => b
  | 2 => c
  | 4 => d
  | 5 => e
  | _ => f

private def nbr (p : Cell) : List Cell :=
  [(p.1+1,p.2), (p.1-1,p.2), (p.1,p.2+1), (p.1,p.2-1)].filter
    (fun q => decide (q.1 < 5 ∧ q.2 < 5 ∧ dist p q = 1))

private theorem next {x y : Board × Cell} (h : tileEdge x y) : y.2 ∈ nbr x.2 := by
  obtain ⟨_, hy, adj, _⟩ := h
  apply List.mem_filter.mpr
  refine ⟨?_, decide_eq_true ⟨hy.1, hy.2, adj⟩⟩
  rcases y with ⟨B,i,j⟩
  simp [dist] at adj
  simp
  omega

private def weight (f : Cell → Nat) : List Cell → Nat
  | [] => 0
  | x :: xs => f x + weight f xs

private def cost (t : Arc) (p q : Cell) := directed t (tag p) (tag q)

private theorem five (i : Nat) (h : i < 5) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega

-- 穷尽 25 个空格位置，只做符号运算，因此同时验证了每一层递推。
private theorem row (t : Arc) (p : Cell) (hp : inside 5 p) :
    1 + weight (cost t p) (nbr p) = limit t (tag p) := by
  rcases p with ⟨i,j⟩
  rcases five i hp.1 with rfl | rfl | rfl | rfl | rfl <;>
    rcases five j hp.2 with rfl | rfl | rfl | rfl | rfl <;>
    simp [nbr, dist, List.filter, weight, cost, tag, sq, directed, limit, Nat.pow_two] <;> omega

-- 只删去来处格本身，即使相同类别的邻格还有其他几个。
private theorem remove {p : Cell} {xs : List Cell} (h : p ∈ xs) :
    ∃ ys : List Cell, (∀ f, weight f ys + f p = weight f xs) ∧
      ∀ y, y ∈ xs → y ≠ p → y ∈ ys := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil p h)
  | cons x xs ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst x
      refine ⟨xs, fun _ => Nat.add_comm _ _, ?_⟩
      intro y hy ne
      exact (List.mem_cons.mp hy).resolve_left ne
    · obtain ⟨ys, eq, keep⟩ := ih ht
      refine ⟨x :: ys, ?_, ?_⟩
      · intro f
        rw [weight, weight, Nat.add_assoc, eq]
      · intro y hy ne
        exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun hy => keep y hy ne))

private abbrev State := Board × Cell

-- 每个下一格只产生一个后继局面；立即返回原格会恢复全部数字块。
private theorem setBy {p x : State} (e : tileEdge p x) :
    x = (swap p.2 x.2 p.1, x.2) := Prod.ext e.2.2.2 rfl

private theorem back {p x y : State} (h : tileEdge p x) (j : tileEdge x y)
    (eq : y.2 = p.2) : y = p := by
  apply Prod.ext _ eq
  rw [j.2.2.2, eq, h.2.2.2, swap_comm x.2 p.2, swap_twice]

-- 表 l 覆盖所有以 p→x 为首步、此后再走至多 r 步的最短路径的终点。
private def Below (p x : State) (r : Nat) (l : List State) : Prop :=
  tileEdge p x → ∀ z k, k ≤ r → Path tileEdge x z k →
    (∀ t, t < k+1 → ¬Path tileEdge p z t) → z ∈ l

private theorem collect {p : State} {r : Nat} (xs : List Cell)
    (ih : ∀ x : State, ∃ l : List State, l.length ≤ cost (arc r) p.2 x.2 ∧ Below p x r l) :
    ∃ l : List State, l.length ≤ weight (cost (arc r) p.2) xs ∧
      ∀ x : State, x.2 ∈ xs → Below p x r l := by
  induction xs with
  | nil => exact ⟨[], Nat.zero_le _, fun x hx => False.elim (List.not_mem_nil _ hx)⟩
  | cons a xs rest =>
    obtain ⟨u, hu, head⟩ := ih (swap p.2 a p.1, a)
    obtain ⟨v, hv, tail⟩ := rest
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [List.length_append, weight]
      exact Nat.add_le_add hu hv
    · intro x hx edge z k hk path short
      rcases List.mem_cons.mp hx with he | ht
      · have eq : x = (swap p.2 a p.1, a) := by rw [← he]; exact setBy edge
        subst x
        exact List.mem_append_of_mem_left v (head edge z k hk path short)
      · exact List.mem_append_of_mem_right u (tail x ht edge z k hk path short)

private theorem subtree (r : Nat) (p x : State) :
    ∃ l : List State, l.length ≤ cost (arc r) p.2 x.2 ∧ Below p x r l := by
  induction r generalizing p x with
  | zero =>
    refine ⟨[x], first _ _, ?_⟩
    intro _ z k hk path _
    have hz : k = 0 := by omega
    subst k
    cases path
    exact List.mem_cons.mpr (.inl rfl)
  | succ r ih =>
    by_cases edge : tileEdge p x
    · obtain ⟨ys, eq, keep⟩ := remove (next (tileSym _ _ edge))
      obtain ⟨l, hl, cover⟩ := collect ys (ih x)
      refine ⟨x :: l, ?_, ?_⟩
      · have h : 1 + weight (cost (arc r) x.2) (nbr x.2) ≤
            cost (arc (r+1)) p.2 x.2 + cost (arc r) x.2 p.2 := by
          rw [row _ _ edge.2.1]
          exact debit (arc r) (tag p.2) (tag x.2)
        rw [← eq] at h
        rw [List.length_cons]
        omega
      · intro _ z k hk path short
        cases path with
        | stop => exact List.mem_cons.mpr (.inl rfl)
        | @step _ y _ t adj tail =>
          have ne : y.2 ≠ p.2 := by
            intro ret
            have h := back edge adj ret
            subst y
            exact short t (by omega) tail
          apply List.mem_cons.mpr
          apply Or.inr
          apply cover y (keep y.2 (next adj) ne) adj z t (by omega) tail
          intro j hj shorter
          exact short (j+1) (by omega) (.step edge shorter)
    · exact ⟨[], Nat.zero_le _, fun h => False.elim (edge h)⟩

-- 根结点不排除来路。非最短路径按长度强归纳，替换为到同一终点的短路径。
private theorem main (x : State) :
    ∃ l : List State, l.length ≤ 110135993 ∧
      ∀ y k, k ≤ 20 → Path tileEdge x y k → y ∈ l := by
  by_cases hx : inside 5 x.2
  · obtain ⟨l, hl, cover⟩ := collect (nbr x.2) (subtree 19 x)
    refine ⟨x :: l, ?_, ?_⟩
    · have h := maxval (tag x.2)
      rw [← row _ _ hx] at h
      rw [List.length_cons]
      omega
    · intro y k
      induction k using Nat.strongInductionOn with
      | ind k ih =>
        intro hk path
        by_cases shorter : ∃ t, t < k ∧ Path tileEdge x y t
        · obtain ⟨t, ht, alt⟩ := shorter
          exact ih t ht (by omega) alt
        · cases path with
          | stop => exact List.mem_cons.mpr (.inl rfl)
          | @step _ u _ t edge tail =>
            exact List.mem_cons.mpr (.inr (cover u (next edge) edge _ t
              (by omega) tail (fun j hj alt => shorter ⟨j, hj, alt⟩)))
  · refine ⟨[x], show 1 ≤ 110135993 by decide, ?_⟩
    intro y k _ path
    cases path with
    | stop => exact List.mem_cons.mpr (.inl rfl)
    | step edge _ => exact False.elim (hx edge.1)

end Coverage.TileBounds

namespace Coverage
open SlideCore

theorem tileBall (x : Board × Cell) :
    ∃ l : List (Board × Cell), l.length ≤ 110135993 ∧
      ∀ y k, k ≤ 20 → Path tileEdge x y k → y ∈ l :=
  TileBounds.main x

#print axioms tileBall
end Coverage
