-- SPDX-License-Identifier: MIT
-- 把新固定位置上的编号当作分类依据，同类内再使用剩余位置的排列。
import CoverFresh

namespace Coverage

-- 用下标的余数选类别，用商选出类中的具体局面。即使不同类别
-- 采用不同的枚举方法，固定位置的编号也能从同一局面唯一恢复。
private theorem combineGroups {X Y : Type} {n k : Nat} (hn : 0 < n)
    (ok : X → Prop) (label : X → Y) (slot : Fin n → Y)
    (inj : ∀ i j, slot i = slot j → i = j)
    (groups : ∀ i, Many (fun x => ok x ∧ label x = slot i) k) :
    Many ok (n * k) := by
  let f := fun i => Classical.choose (groups i)
  have spec := fun i => Classical.choose_spec (groups i)
  let digit : Nat → Fin n := fun x => ⟨x % n, Nat.mod_lt x hn⟩
  refine ⟨fun x => f (digit x) (x / n), ?_, ?_⟩
  · intro x hx
    exact ((spec (digit x)).1 _ (Nat.div_lt_of_lt_mul hx)).1
  · intro x y hx hy heq
    have dx := Nat.div_lt_of_lt_mul hx
    have dy := Nat.div_lt_of_lt_mul hy
    have eq : digit x = digit y := inj _ _ (by
      have ax := ((spec (digit x)).1 _ dx).2
      have ay := ((spec (digit y)).1 _ dy).2
      exact ax.symm.trans ((congrArg label heq).trans ay))
    change f (digit x) (x / n) = f (digit y) (y / n) at heq
    rw [← eq] at heq
    have eqDiv : x / n = y / n := (spec (digit x)).2 _ _ dx dy heq
    have eqMod : x % n = y % n := congrArg Fin.val eq
    have h := Nat.div_add_mod x n
    rw [eqDiv, eqMod, Nat.div_add_mod] at h
    exact h.symm

-- 在没有重复格子的列表中，编号为 i、j 的格子相同就意味着 i = j。
private theorem uniqueIndex {P : Type} (l : List P) (nd : Fresh l) :
    ∀ i j : Fin l.length, l.get i = l.get j → i = j := by
  induction l with
  | nil =>
    intro i
    exact Fin.elim0 i
  | cons p l ih =>
    rw [Fresh] at nd
    rintro ⟨i,hi⟩ ⟨j,hj⟩ h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have eq : p = l.get ⟨j,hj'⟩ := h
        exact False.elim (nd.1 (eq.symm ▸ List.get_mem l j hj'))
    | succ i =>
      have hi' := Nat.lt_of_succ_lt_succ hi
      cases j with
      | zero =>
        have eq : l.get ⟨i,hi'⟩ = p := h
        exact False.elim (nd.1 (eq ▸ List.get_mem l i hi'))
      | succ j =>
        have hj' := Nat.lt_of_succ_lt_succ hj
        have e := ih nd.2 ⟨i,hi'⟩ ⟨j,hj'⟩ h
        exact Fin.ext (congrArg Nat.succ (congrArg Fin.val e))

-- 剩余格子不足三个时，保留当前局面即可。末两格的次序受奇偶性限制。
private theorem singletonFamily {X : Type} {ok : X → Prop} {x : X} (h : ok x) :
    Many ok 1 := by
  exact ⟨fun _ => x, fun _ _ => h, fun i j hi hj _ => by omega⟩

-- 每轮固定列表首格。在还剩至少三个格子时，可以把每一个现有编号
-- 都选作首格的编号。另两格用于第二次交换，从而保持置换的奇偶性。
theorem many {X P T : Type} (ok : X → Prop) (usable : P → Prop) (see : X → P → T)
    (sep : ∀ x, ok x → ∀ p q, usable p → usable q → see x p = see x q → p = q)
    (step : ∀ x, ok x → ∀ p a b c, usable p → usable a → usable b → usable c →
      p ≠ a → p ≠ b → p ≠ c → b ≠ c →
      ∃ y, ok y ∧ see y p = see x a ∧
        ∀ q, q ≠ p → q ≠ a → q ≠ b → q ≠ c → see y q = see x q)
    (start : X) (good : ok start) (l : List P) (nd : Fresh l)
    (cells : ∀ p, p ∈ l → usable p) : Many ok (count l.length) := by
  induction l generalizing ok usable start with
  | nil => exact singletonFamily good
  | cons p l ih =>
    cases l with
    | nil => exact singletonFamily good
    | cons b t =>
      cases t with
      | nil => exact singletonFamily good
      | cons c rest =>
        let xs := b :: c :: rest
        let all := p :: xs
        have len : count all.length = all.length * count xs.length := rfl
        change Many ok (count all.length)
        rw [len]
        have loc : ∀ i : Fin all.length, usable (all.get i) :=
          fun i => cells _ (List.get_mem all i.val i.isLt)
        apply combineGroups (Nat.zero_lt_succ _) ok (fun x => see x p)
          (fun i : Fin all.length => see start (all.get i))
        · intro i j eq
          exact uniqueIndex all nd i j (sep start good _ _ (loc i) (loc j) eq)
        intro i
        have no : p ∉ xs ∧ Fresh xs := nd
        have free : ∀ q, q ∈ xs → usable q ∧ p ≠ q := by
          intro q hq
          exact ⟨cells _ (List.mem_cons.mpr (.inr hq)),
            fun e => no.1 (e.symm ▸ hq)⟩
        have hb := free b (by simp [xs])
        have hc := free c (by simp [xs])
        have bc : b ≠ c := by
          have hb' : b ∉ c :: rest ∧ Fresh (c :: rest) := no.2
          intro e
          exact hb'.1 (List.mem_cons.mpr (.inl e))
        -- 要放入的数字块可能已在首格，这一类直接从原局面继续。
        have first : ∃ y, ok y ∧ see y p = see start (all.get i) := by
          by_cases eq : p = all.get i
          · exact ⟨start, good, congrArg (see start) eq⟩
          obtain ⟨y, yes, action, _⟩ := step start good p (all.get i) b c
            (cells p (by simp)) (loc i) hb.1 hc.1 eq hb.2 hc.2 bc
          exact ⟨y, yes, action⟩
        obtain ⟨y, yes, fixed⟩ := first
        -- 将刚才的等式加入局面条件，同时禁止再动首格。递归调用的
        -- 每次交换都避开已固定的位置，所以这一条件一直保持到结束。
        apply ih (fun x => ok x ∧ see x p = see start (all.get i))
          (fun q => usable q ∧ p ≠ q) _ _ y ⟨yes, fixed⟩ no.2 free
        · intro x okx q r hq hr e
          exact sep x okx.1 q r hq.1 hr.1 e
        · intro x okx q a u v hq ha hu hv qa qu qv uv
          obtain ⟨z, okz, action, same⟩ :=
            step x okx.1 q a u v hq.1 ha.1 hu.1 hv.1 qa qu qv uv
          have keep := (same p hq.2 ha.2 hu.2 hv.2).trans okx.2
          exact ⟨z, ⟨okz, keep⟩, action, same⟩

#print axioms many
end Coverage
