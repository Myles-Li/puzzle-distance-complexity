-- 部分注入配对的代价补全至多翻倍，不依赖未指定的格数。
import sparse.ExactSort
namespace ExactShift
open SlideCore SlideCore.Finishing SharedLine Freight Lane
variable {n N i : Nat} {f g : Points} {p q : Cell} {A : Board}

theorem move_cost (A : Board) (hp : inside n p) (hq : inside n q) :
    mass n (swap p q A) ≤ mass n A + 2*dist p (A q) := by
  let a := dist p (A p)
  let b := dist p (A q)
  have each (z : Cell) : dist z (swap p q A z) + (if z=p then a else 0) ≤
      dist z (A z) + (if z=p then b else 0) + (if z=q then b+a else 0) := by
    by_cases eq : z=p
    · subst z;rw [sw_left,if_pos rfl,if_pos rfl]
      dsimp only [a,b];omega
    by_cases h : z=q
    · subst z;rw [sw_right,if_neg eq,if_neg eq,if_pos rfl]
      have x := tri q p (A p)
      have u := tri q (A q) p
      rw [dist_symm (A q) p] at u
      dsimp only [a,b];omega
    rw [sw_away _ eq h,if_neg eq,if_neg eq,if_neg h];omega
  have m := total_mono (n*n) (fun i _ => each (square n i))
  rw [total_add,total_add,total_add] at m
  have u : mass n (swap p q A) + Whole n (fun z => if z=p then a else 0) ≤
      mass n A + Whole n (fun z => if z=p then b else 0) +
      Whole n (fun z => if z=q then b+a else 0) := m
  rw [whole_spot hp a,whole_spot hp b,whole_spot hq (b+a)] at u
  change _ ≤ _ + 2*b
  omega

theorem regular_id (n : Nat) : Regular n id :=
  ⟨fun {_ _} h => h,fun _ ne => False.elim (ne rfl),
    fun _ h => h,fun _ _ _ _ h => h,fun _ h => ⟨_,h,rfl⟩⟩

theorem fill (w : Good n N f) (v : Good n N g) :
    ∃ A, Regular n A ∧ (∀ i, i<N → A (f i)=g i) ∧ mass n A ≤ 2*cost N f g := by
  induction N with
  | zero =>
    exact ⟨id,regular_id n,fun _ h => by omega,by simp [mass,Whole,dist,zero_total]⟩
  | succ N ih =>
    have shrink {k : Points} (u : Good n (N+1) k) : Good n N k :=
      ⟨fun _ h => u.valid _ (by omega),fun _ _ x y => u.inj _ _ (by omega) (by omega)⟩
    obtain ⟨A,r,earlier,bill⟩ := ih (shrink w) (shrink v)
    have p := w.valid N (by omega)
    obtain ⟨q,iq,target⟩ := r.board.onto _ (v.valid N (by omega))
    refine ⟨_,r.sw p iq,?_,?_⟩
    · intro i hi
      by_cases eq : i=N
      · subst i;rw [sw_left,target]
      have ne : f i≠f N := fun t => eq (w.inj _ _ hi (by omega) t)
      have e : f i≠q := by
        intro z
        have u := earlier i (by omega)
        rw [z,target] at u
        exact eq (v.inj _ _ hi (by omega) u.symm)
      rw [sw_away _ ne e,earlier _ (by omega)]
    have h := move_cost A p iq
    rw [target] at h
    rw [cost,total,Nat.mul_add]
    exact Nat.le_trans h (Nat.add_le_add_right bill _)

theorem close_partial (w : Good n N f) (v : Good n N g)
    (hp : inside n p) (nf : ¬Covers N f p) (ng : ¬Covers N g p) :
    ∃ A, Regular n A ∧ A p=p ∧ (∀ i, i<N → A (f i)=g i) ∧ md n A p ≤ 2*cost N f g := by
  obtain ⟨A,r,atF,bill⟩ := fill (w.extend hp nf) (v.extend hp ng)
  have endP := atF N (by omega)
  rw [push_here,push_here] at endP
  rw [cost,total,push_here,push_here,show dist p p=0 by simp [dist],Nat.add_zero] at bill
  have eq : total N (fun i => dist (push N f p i) (push N g p i)) = cost N f g := by
    apply total_change;intro i hi;rw [push_old hi,push_old hi]
  rw [eq] at bill
  refine ⟨_,r,endP,?_,Nat.le_trans (total_mono _ ?_) bill⟩
  · intro i hi
    have e := atF i (by omega)
    rw [push_old hi,push_old hi] at e
    exact e
  intro i _;dsimp only;split <;>omega

theorem partial_local (hn : 5 ≤ n) (w : Good n N f) (v : Good n N g)
    (hp : inside n p) (nf : ¬Covers N f p) (ng : ¬Covers N g p)
    (len : N+3 ≤ n*n) (B : Board) :
    ∃ C, Run n B C p p (3000000*(cost N f g + n*n)) ∧
      ∀ i, i<N → C (g i)=B (f i) := by
  obtain ⟨A,u,ap,seq,bill⟩ := close_partial w v hp nf ng
  obtain ⟨E,r,debt⟩ := debt_solve hn u hp ap
  obtain ⟨D,s,done⟩ := debt_pay hn hp len g debt
  obtain ⟨F,eq⟩ := reassign u.inj B
  have whole := run_labels (r.trans s) F
  rw [eq] at whole
  refine ⟨_,whole.weaken ?_,?_⟩
  · have nn := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
    rw [Nat.mul_one] at nn
    omega
  · intro i hi
    have a := congrFun eq (f i)
    change F (A (f i))=B (f i) at a
    rw [done i hi,← seq i hi,a]

#print axioms fill
#print axioms partial_local
end ExactShift
