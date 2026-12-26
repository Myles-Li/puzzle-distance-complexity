-- 期界变化。给定空格亦随之移动的实格置换，除指定的一对备用格外全部实现。
import sparse.ExactSort
namespace ExactShift
open SlideCore SlideCore.Finishing Freight SharedLine Lane
variable {n d : Nat} {p q a b u v : Cell} {A B C : Board}

theorem full_jump (r : Regular n A) (hp : inside n p) (aq : A p=q) :
    Hop n A id p q (2*md n A p + 24*n + 16*(n*n)) := by
  by_cases same : p=q
  · rw [←same] at aq ⊢
    exact (nominal r hp aq).weaken (by omega)
  have hq : inside n q := aq ▸ r.board.valid p hp
  have fixed : swap p q A q=q := (sw_right _ _ _).trans aq
  have k := nominal (r.sw hp hq) hq fixed
  have bill := md_open (A:=A) hp hq same
  have bound := dist_cap hp hq
  have pos := dist_pos same
  exact ((Hop.single A hp hq same).trans k).weaken (by omega)

theorem adjust (hn : 5≤n) (hq : inside n q) (ha : inside n a) (hb : inside n b)
    (qa : q≠a) (qb : q≠b) (ab : a≠b) (debt : Debt n q id A) :
    ∃ E, Run n A E q q (2992*(n+n)) ∧ ∀ p, p≠a → p≠b → E p=p := by
  rcases debt with eq|⟨u,v,w,eq⟩
  · subst A;exact ⟨id,.stop hq,fun _ _ _ => rfl⟩
  subst A
  have fit : fits n (0,0) n n := by simp [fits,hn]
  have here (x) (h : inside n x) : within (0,0) n n x := by
    simpa [inside,within] using h
  have r := local_transport.2 (swap u v id) fit (here _ hq) (here _ w.one)
    (here _ w.two) (here _ ha) (here _ hb) w.pu w.pv qa qb w.uv ab
  rw [swap_twice] at r
  exact ⟨_,r,fun _ pa pb => sw_away _ pa pb⟩

theorem relocate (hn : 5≤n) (r : Regular n A) (hp : inside n p) (aq : A p=q)
    (ha : inside n a) (hb : inside n b) (qa : q≠a) (qb : q≠b) (ab : a≠b)
    (B : Board) :
    ∃ C, Run n B C p q (4000000*(mass n A+n*n)) ∧
      ∀ x, A x≠a → A x≠b → C (A x)=B x := by
  obtain ⟨E,run,debt⟩ := (full_jump r hp aq).realize hn (Or.inl rfl)
  have hq : inside n q := aq ▸ r.board.valid p hp
  obtain ⟨D,post,done⟩ := adjust hn hq ha hb qa qb ab debt
  obtain ⟨F,eq⟩ := reassign r.inj B
  have whole := run_labels (run.trans post) F
  rw [eq] at whole
  refine ⟨_,whole.weaken ?_,?_⟩
  · have m : md n A p ≤ mass n A := by
      apply total_mono
      intro i _
      dsimp only
      split <;> omega
    have nn := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    rw [Nat.mul_one] at nn
    omega
  intro x xa xb
  rw [done _ xa xb]
  exact congrFun eq x

#print axioms relocate
end ExactShift
