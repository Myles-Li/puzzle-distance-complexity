-- SPDX-License-Identifier: MIT
-- 一组互异非负数之和至少为等长初始区间之和。
-- 取各线的小端点，再取从右边数的大端点，分别套用此界。
import MDBlockOrder
namespace MDGrid
open DirectedTRVB
variable {A T C : Type}

theorem leastIn (f : A → Nat) (x : A) (l : List A) :
    ∃ a∈x::l, ∀ z∈x::l, f a ≤ f z := by
  induction l generalizing x with
  | nil => exact ⟨x,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨a,m,h⟩ := ih y
    by_cases e : f x ≤ f a
    · refine ⟨x,by simp,?_⟩
      intro z k
      rcases List.mem_cons.mp k with rfl|k
      · exact Nat.le_refl _
      exact Nat.le_trans e (h z k)
    refine ⟨a,List.mem_cons_of_mem _ m,?_⟩
    intro z k
    rcases List.mem_cons.mp k with rfl|k
    · omega
    exact h z k

theorem dropOnce {l r : List A} {x : A} (h : Apart (l++x::r)) :
    Apart (l++r) ∧ x∉l++r := by
  induction l with
  | nil => exact ⟨h.2,h.1⟩
  | cons y l ih =>
    have k := ih h.2
    rcases h with ⟨a,_⟩
    change y∉l++x::r at a
    rw [mem_plus,List.mem_cons] at a
    refine ⟨⟨?_,k.1⟩,?_⟩
    · change y∉l++r
      rw [mem_plus]
      intro m
      exact a (Or.imp_right Or.inr m)
    intro m
    rcases List.mem_cons.mp m with rfl|t
    · exact a (.inr (.inl rfl))
    exact k.2 t

theorem mass.stair (f : A → Nat) (inj : ∀ i j, f i=f j → i=j) (l : List A) (h : Apart l) :
    l.length*l.length ≤ 2*mass f l + l.length := by
  have step (n : Nat) (u : List A) (a : Apart u) (len : u.length=n)
      (p : Nat) (ok : ∀ i∈u, p ≤ f i) : n*n+2*(p*n) ≤ 2*mass f u + n := by
    induction n generalizing u p with
    | zero => simp
    | succ n ih =>
      cases u with
      | nil => contradiction
      | cons x l =>
        obtain ⟨j,m,small⟩ := leastIn f x l
        have k := ok j m
        obtain ⟨r,t,e⟩ := trim m
        rw [e] at a len small ⊢
        obtain ⟨a',off⟩ := dropOnce a
        have len' : (r++t).length=n := by
          simp only [List.length_append,List.length_cons] at len ⊢
          omega
        have up (i) (im : i∈r++t) : p+1 ≤ f i := by
          have bad : f j ≠ f i := fun eq => off ((inj _ _ eq).symm ▸ im)
          have u := small i (mem_plus.mpr (Or.imp_right (List.mem_cons_of_mem _) (mem_plus.mp im)))
          omega
        have d := ih _ a' len' (p+1) up
        rw [mass.join] at d
        rw [mass.join,mass.cons,Nat.mul_succ,Nat.succ_mul,Nat.mul_succ]
        rw [Nat.add_mul,Nat.one_mul] at d
        omega
  have u := step _ l h rfl 0 (fun _ _ => Nat.zero_le _)
  simpa using u

variable [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def smallEnd (e : Pin T C) := col N e (!west N e)
def rightGap (e : Pin T C) := width N - 1 - col N e (west N e)

theorem small_injective (i j : Pin T C) (eq : smallEnd N i=smallEnd N j) : i=j :=
  (col_inj N eq).1

theorem gap_injective (i j : Pin T C) (eq : rightGap N i=rightGap N j) : i=j := by
  have l := col_lt N i (west N i)
  have r := col_lt N j (west N j)
  unfold rightGap at eq
  have t : col N i (west N i)=col N j (west N j) := by omega
  exact (col_inj N t).1

theorem block_balance (i : Pin T C) :
    blockCost N i+(smallEnd N i+rightGap N i) = 2*(row N i)+width N := by
  have u := col_lt N i true
  have v := col_lt N i false
  unfold blockCost smallEnd rightGap row
  by_cases s : col N i false < col N i true <;> simp [west,s] <;> omega

theorem block_tight :
    blocks N + ((pins N).seq.length*(pins N).seq.length) ≤
    2*mass (row N) (pins N).seq + width N*(pins N).seq.length + (pins N).seq.length := by
  have s := mass.stair (smallEnd N) (small_injective N) _ (pins N).clean
  have g := mass.stair (rightGap N) (gap_injective N) _ (pins N).clean
  have p := mass.same (block_balance N) (pins N).seq
  rw [mass.add,mass.add,mass.add,mass.muli,mass.const] at p
  change blocks N + (mass (smallEnd N) _ + mass (rightGap N) _) =
    2*mass (row N) _+_ at p
  omega

end MDGrid
#print axioms MDGrid.block_tight
