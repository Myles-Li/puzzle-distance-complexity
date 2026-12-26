-- 把最短字的正规形推进到边长下界 3M+1。第二条标记行排除第一行绕回 n−1 步。
import LoopNoSkip
namespace LoopLock.Normal
open Step
theorem row_residue {n r z : Int} {w : Word} {exc : List Int}
    (few : (vert w : Int)+exc.length < n)
    (normal : ∀ p : Int, 0 ≤ p → p<n → avoid n p exc →
      (run n (r,p) w).2%n = (p+z)%n) :
    ∃ p, (p+vx n r w)%n=(p+z)%n := by
  let t := w.map transpose
  have len : ((blockers n r 0 t ++ exc).length : Int) < n := by
    rw [List.length_append,blocker_count]
    unfold vert at few
    dsimp [t]
    omega
  obtain ⟨p,hp,hu,ha⟩ := fresh len
  obtain ⟨hb,he⟩ := avoid_append.mp ha
  have e := normal p hp hu he
  have q := unblocked hb
  simp only [Int.add_zero] at q
  have tr : run n (flip (r,p)) t = flip (run n (r,p) w) := transpose_run n (r,p) w
  change run n (p,r) t = flip (run n (r,p) w) at tr
  rw [q] at tr
  have et := congrArg Prod.fst tr
  change p+vy n r t=(run n (r,p) w).2 at et
  rw [←et] at e
  exact ⟨p,e⟩

theorem cost_pair {n r s : Int} (ne : r%n≠s%n) (w : Word) :
    cost n r w+cost n s w≤w.length := by
  induction w with
  | nil => simp [cost]
  | cons t w ih =>
    cases t with
    | H i b => simp [cost,hit]; omega
    | V i b =>
      simp [cost,hit]
      split <;> split <;> omega

theorem second {rows : List Int} (m : 2≤rows.length) (d : distinct rows) (r : Int) :
    ∃ s, s∈rows ∧ r≠s := by
  cases rows with
  | nil => simp at m
  | cons i is =>
    cases is with
    | nil => simp at m
    | cons j js =>
      by_cases e : r=i
      · subst i
        exact ⟨j,List.mem_cons.mpr (Or.inr (List.mem_cons_self _ _)),
          fun h => d.1 (List.mem_cons.mpr (Or.inl h))⟩
      · exact ⟨i,List.mem_cons_self _ _,e⟩

theorem wide_net {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (short : (w.length : Int)<n) (nn : 2≤n) (m : 2≤rows.length)
    (size : cols.length ≤ rows.length)
    (lay : Layout n t rows cols x) (diff : distinct rows)
    (done : Realizes n rows x w) :
    ∀ r, 0 ≤ r → r < n → vx n r w = if r ∈ rows then 1 else 0 := by
  have hc := many_horizontal nn lay diff done
  have sums := count_moves w
  have few : (vert w : Int)+cols.length < n := by omega
  have ring : ∀ r, r ∈ rows → ∃ p, (p+vx n r w)%n=(p+1)%n := by
    intro r hr
    apply row_residue few
    intro c _ _ hc
    have e := (done.ring r hr c).2
    rw [lay.support r hr c hc,Int.sub_zero] at e
    exact e
  intro r hr hu
  by_cases hm : r ∈ rows
  · rw [if_pos hm]
    obtain ⟨s,hs,ne⟩ := second m diff r
    have modNe : r%n≠s%n := fun e => ne (canonical_eq ⟨hr,hu⟩ (lay.canonical s hs) e)
    obtain ⟨p,e⟩ := ring r hm
    obtain ⟨q,f⟩ := ring s hs
    let u := w.map transpose
    have len : u.length=w.length := List.length_map _ _
    have pair := cost_pair modNe u
    have v := vy_bound n r u
    have z := vy_bound n s u
    change (p+vy n r u)%n=(p+1)%n at e
    change (q+vy n s u)%n=(q+1)%n at f
    have nz : vy n s u≠0 := by
      intro g
      rw [g] at f
      have := mod_small f (by omega) (by omega)
      omega
    have := mod_small e (by omega) (by omega)
    change vy n r u=1
    omega
  · rw [if_neg hm]
    apply tight_horizontal (exc:=cols) (by simp; omega) few
    intro c _ _ hc
    have hf : ∀ s, s ∈ rows → r%n ≠ (s-x s c)%n := by
      intro s hs e
      rw [lay.support s hs c hc, Int.sub_zero] at e
      have z := canonical_eq ⟨hr,hu⟩ (lay.canonical s hs) e
      exact hm (z.symm ▸ hs)
    simpa using (done.fixed r c hf).2

#print axioms wide_net
end LoopLock.Normal
