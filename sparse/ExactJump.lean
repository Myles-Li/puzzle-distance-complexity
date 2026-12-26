-- 任意远跳串的真实滑步模拟。只在空格身旁保留一个可选的奇偶修正对。
import sparse.ExactOrbit
import sparse.BoxAux
import SlideParity
namespace ExactShift
open SlideCore SlideCore.Finishing SharedGrid Freight Lane
variable {n k D : Nat} {p q a b u v : Cell} {A B C : Board}

structure Near (n : Nat) (p u v : Cell) : Prop where
  one : inside n u
  two : inside n v
  du : dist p u ≤ 3
  dv : dist p v ≤ 3
  pu : p ≠ u
  pv : p ≠ v
  uv : u ≠ v

def Debt (n : Nat) (p : Cell) (nominal actual : Board) :=
  actual=nominal ∨ ∃ u v, Near n p u v ∧ actual=swap u v nominal

theorem pair_near (hn : 5 ≤ n) (p : Cell) (hq : inside n q) :
    ∃ u v, Near n q u v ∧ p ≠ u ∧ p ≠ v := by
  let r := min q.1 (n-3)
  have r1 : r ≤ q.1 := by dsimp only [r];omega
  have r2 : r+2 < n := by dsimp only [r];omega
  have r3 : q.1 ≤ r+2 := by have := hq.1;dsimp only [r];omega
  have row : ∃ i, r ≤ i ∧ i ≤ r+2 ∧ q.1 ≠ i ∧ p.1 ≠ i := by
    by_cases h : q.1 ≠ r ∧ p.1 ≠ r
    · exact ⟨r,by omega⟩
    by_cases j : q.1 ≠ r+1 ∧ p.1 ≠ r+1
    · exact ⟨r+1,by omega⟩
    exact ⟨r+2,by omega⟩
  obtain ⟨i,hi,ti,qi,pi⟩ := row
  let j := if q.2=0 then 1 else q.2-1
  have jj := hq.2
  have ji : j<n ∧ q.2 ≠ j ∧ q.2 ≤ j+1 ∧ j ≤ q.2+1 := by
    dsimp only [j];split <;> omega
  refine ⟨(i,q.2),(i,j),⟨⟨by dsimp;omega,jj⟩,⟨by dsimp;omega,ji.1⟩,?_,?_,
    fun e => qi (congrArg Prod.fst e),fun e => qi (congrArg Prod.fst e),
    fun e => ji.2.1 (congrArg Prod.snd e)⟩,fun e => pi (congrArg Prod.fst e),
    fun e => pi (congrArg Prod.fst e)⟩ <;> simp only [dist] <;> omega

theorem around (hn : 5 ≤ n) (p : Cell) (hd : 2 ≤ D) :
    ∃ o z, fits n o z z ∧ z ≤ 2*D+1 ∧
      ∀ x, inside n x → dist p x ≤ D → within o z z x := by
  by_cases h : 2*D+1 ≤ n
  · exact ⟨_,_,frame_fits hd h p,Nat.le_refl _,fun _ => frame_in h⟩
  refine ⟨(0,0),n,by simp [fits,hn],by omega,?_⟩
  intro x ix _
  simpa [within,inside] using ix

theorem separate (A : Board) (pu : p≠u) (pv : p≠v) (qu : q≠u) (qv : q≠v) :
    swap p q (swap u v A) = swap u v (swap p q A) := by
  funext x
  by_cases xp : x=p
  · subst x; rw [sw_left,sw_away _ qu qv,sw_away _ pu pv,sw_left]
  by_cases xq : x=q
  · subst x; rw [sw_right,sw_away _ pu pv,sw_away _ qu qv,sw_right]
  by_cases xu : x=u
  · subst x; rw [sw_away _ xp xq,sw_left,sw_left,sw_away _ (Ne.symm pv) (Ne.symm qv)]
  by_cases xv : x=v
  · subst x; rw [sw_away _ xp xq,sw_right,sw_right,sw_away _ (Ne.symm pu) (Ne.symm qu)]
  rw [sw_away _ xp xq,sw_away _ xu xv,sw_away _ xu xv,sw_away _ xp xq]

-- 先将旧修正对转移到下一空格附近的指定对，再与此次跳跃的奇偶合并。
theorem advance (hn : 5 ≤ n) (hp : inside n p) (hq : inside n q) (pq : p≠q)
    (debt : Debt n p A B) :
    ∃ C, Run n B C p q (90000*(dist p q+1)) ∧ Debt n q (swap p q A) C := by
  obtain ⟨u,v,w,pu,pv⟩ := pair_near hn p hq
  obtain ⟨o,z,fit,side,take⟩ := around hn p (show 2 ≤ dist p q+3 by omega)
  have ip := take p hp (by simp [dist])
  have iq := take q hq (by omega)
  have iu := take u w.one (Nat.le_trans (tri p q u) (Nat.add_le_add_left w.du _))
  have iv := take v w.two (Nat.le_trans (tri p q v) (Nat.add_le_add_left w.dv _))
  have go (F : Board) := local_transport.1 F fit ip iq iu iv pq pu pv w.pu w.pv w.uv
  have bound : 2992*(z+z)+2992*(z+z) ≤ 90000*(dist p q+1) := by omega
  rcases debt with eq | ⟨a,b,old,eq⟩
  · subst B
    refine ⟨_,(go A).weaken (by omega),?_⟩
    unfold jump
    split
    · exact Or.inr ⟨u,v,w,rfl⟩
    · exact Or.inl rfl
  · subst B
    have ia := take a old.one (Nat.le_trans old.du (by omega))
    have ib := take b old.two (Nat.le_trans old.dv (by omega))
    have reset := local_transport.2 (swap a b A) fit ip ia ib iu iv
      old.pu old.pv pu pv old.uv w.uv
    rw [swap_twice] at reset
    refine ⟨_,(reset.trans (go (swap u v A))).weaken bound,?_⟩
    unfold jump
    rw [separate A pu pv w.pu w.pv,swap_twice]
    split
    · exact Or.inl rfl
    · exact Or.inr ⟨u,v,w,rfl⟩

theorem Hop.realize (h : Hop n A B p q k) (hn : 5 ≤ n) (debt : Debt n p A C) :
    ∃ E, Run n C E p q (90000*k) ∧ Debt n q B E := by
  induction h generalizing C with
  | stop hp => exact ⟨C,.stop hp,debt⟩
  | step hp hq ne _ ih =>
    obtain ⟨F,run,next⟩ := advance hn hp hq ne debt
    obtain ⟨E,r2,last⟩ := ih next
    rw [Nat.mul_add]
    exact ⟨E,run.trans r2,last⟩

theorem debt_solve (hn : 5 ≤ n) (u : Regular n A) (hp : inside n p) (ap : A p=p) :
    ∃ E, Run n A E p p (90000*(2*md n A p + 16*n + 16*(n*n))) ∧ Debt n p id E :=
  (nominal u hp ap).realize hn (Or.inl rfl)

theorem exact_solve (hn : 5 ≤ n) (h : Run n A id p p k) :
    Run n A id p p (90000*(2*md n A p + 16*n + 16*(n*n))) := by
  obtain ⟨i,c,ap⟩ := reached h
  obtain ⟨E,r,debt⟩ := debt_solve hn ⟨i,c,of_sol h⟩ h.src ap
  rcases debt with e|⟨u,v,w,e⟩
  · subst E; exact r
  · subst E
    exact False.elim (no_single w.one w.two w.uv (r.reverse.trans h))

#print axioms advance
#print axioms debt_solve
#print axioms exact_solve
end ExactShift
