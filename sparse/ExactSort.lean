-- 精确整理、任意部分对应与可达性。所有结论都返回 SlideCore.Run。
import sparse.ExactMatch
namespace ExactShift
open SlideCore SlideCore.Finishing Freight SharedLine Lane
variable {n N k : Nat} {f g : Points} {x y p q : Cell} {A B : Board}

theorem run_labels (r : Run n A B p q k) (F : Board) :
    Run n (fun x => F (A x)) (fun x => F (B x)) p q k := by
  induction r with
  | stop hp => exact .stop hp
  | step hp hq eq _ ih => exact .step hp hq eq ih

theorem reassign (i : Inj A) (B : Board) : ∃ F : Board, (fun x => F (A x)) = B := by
  let _ : ∀ y, Decidable (∃ x, A x=y) := fun _ => Classical.propDecidable _
  let F : Board := fun y => if h : ∃ x, A x=y then B (Classical.choose h) else y
  refine ⟨F,?_⟩
  funext x
  have h : ∃ z, A z=A x := ⟨x,rfl⟩
  dsimp only [F]
  rw [dif_pos h, i (Classical.choose_spec h)]

theorem spare_two (len : N+3 ≤ n*n) (g : Points) (p : Cell) :
    ∃ a b, inside n a ∧ inside n b ∧ p≠a ∧ p≠b ∧ a≠b ∧ ¬Covers N g a ∧ ¬Covers N g b := by
  obtain ⟨a,ha⟩ := Freight.fresh (by omega : N+1 < n*n) (push N g p)
  obtain ⟨b,hb⟩ := Freight.fresh (by omega : N+1+1 < n*n) (push (N+1) (push N g p) a)
  rw [pending_next] at ha
  rw [pending_next,pending_next] at hb
  exact ⟨a,b,ha.1.1,hb.1.1.1,ha.2,hb.1.2,hb.2,ha.1.2,hb.1.1.2⟩

theorem debt_pay (hn : 5 ≤ n) (hp : inside n p)
    (len : N+3 ≤ n*n) (g : Points) (debt : Debt n p id A) :
    ∃ E, Run n A E p p (2992*(n+n)) ∧ ∀ i, i<N → E (g i)=g i := by
  rcases debt with eq|⟨u,v,w,eq⟩
  · subst A; exact ⟨id,.stop hp,fun _ _ => rfl⟩
  subst A
  obtain ⟨a,b,ha,hb,pa,pb,ab,na,nb⟩ := spare_two len g p
  have fit : fits n (0,0) n n := by simp [fits,hn]
  have here (x) (h : inside n x) : within (0,0) n n x := by
    simpa [inside,within] using h
  have r := local_transport.2 (swap u v id) fit (here _ hp) (here _ w.one)
    (here _ w.two) (here _ ha) (here _ hb) w.pu w.pv pa pb w.uv ab
  rw [swap_twice] at r
  refine ⟨_,r,?_⟩
  intro i hi
  exact sw_away _ (fun e => na ⟨i,hi,e⟩) (fun e => nb ⟨i,hi,e⟩)

-- 任意两个注入清单只需避开空格，至少另有两个未指定目标。
theorem partial_sort (hn : 5 ≤ n) (w : Good n N f) (v : Good n N g)
    (hp : inside n p) (nf : ¬Covers N f p) (ng : ¬Covers N g p)
    (len : N+3 ≤ n*n) (B : Board) :
    ∃ C, Run n B C p p (3000000*(cost N f g + n*(n*n-N) + n*n)) ∧
      ∀ i, i<N → C (g i)=B (f i) := by
  obtain ⟨A,u,ap,seq,bill⟩ := complete w v hp nf ng
  obtain ⟨E,r,debt⟩ := debt_solve hn u hp ap
  obtain ⟨D,s,done⟩ := debt_pay hn hp len g debt
  obtain ⟨F,eq⟩ := reassign u.inj B
  have whole := run_labels (r.trans s) F
  rw [eq] at whole
  refine ⟨_,whole.weaken ?_,?_⟩
  · have nn := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    rw [Nat.mul_one] at nn
    rw [Nat.mul_assoc] at bill
    have nn' := Nat.zero_le (n*(n*n-N))
    omega
  · intro i hi
    have a := congrFun eq (f i)
    change F (A (f i))=B (f i) at a
    rw [done i hi,← seq i hi,a]

theorem parity_solve (hn : 5 ≤ n) (u : Regular n A) (hp : inside n p) (ap : A p=p)
    (even : sign (area n n) A=sign (area n n) id) :
    Run n A id p p (90000*(2*md n A p + 16*n + 16*(n*n))) := by
  obtain ⟨E,r,debt⟩ := debt_solve hn u hp ap
  rcases debt with e | ⟨x,y,w,e⟩
  · subst E; exact r
  subst E
  have inv := painted_run r u.inj u.ok
  have i : Inj id := fun {_ _} h => h
  have c : Closed n id := fun _ e => False.elim (e rfl)
  have flip := sign_flip i (on_all c) ((amem x n n).mpr w.one) ((amem y n n).mpr w.two) w.uv
  change sign (area n n) (swap x y id)=!sign (area n n) id at flip
  unfold painted at inv
  rw [even,flip] at inv
  cases a : sign (area n n) id <;> rw [a] at inv <;> split at inv <;> contradiction

#print axioms partial_sort
#print axioms parity_solve
end ExactShift
