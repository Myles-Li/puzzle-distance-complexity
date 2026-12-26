-- 按非空格的总曼哈顿位移付费。此文件的远跳只记录名义作用，暂不处理滑步奇偶。
import models.TourStep
import models.BlankNormal
import SlideSign
namespace ExactShift
open SlideCore SlideCore.Finishing Freight SharedLine Lane

inductive Hop (n : Nat) : Board → Board → Cell → Cell → Nat → Prop where
  | stop {A : Board} {p : Cell} {d : Nat} (hp : inside n p) : Hop n A A p p d
  | step {A B : Board} {p q r : Cell} {d : Nat}
      (hp : inside n p) (hq : inside n q) (ne : p ≠ q)
      (tail : Hop n (swap p q A) B q r d) : Hop n A B p r (dist p q + 1 + d)

variable {n d e : Nat} {p q r a b y : Cell} {A B C : Board}

theorem Hop.weaken (h : Hop n A B p q d) (le : d ≤ e) : Hop n A B p q e := by
  induction h generalizing e with
  | stop hp => exact .stop hp
  | @step _ _ p q r d hp hq ne _ ih =>
    have eq : e=dist p q+1+(e-(dist p q+1)) := by omega
    rw [eq]
    exact .step hp hq ne (ih (by omega))

theorem Hop.trans (h : Hop n A B p q d) (g : Hop n B C q r e) :
    Hop n A C p r (d+e) := by
  induction h with
  | stop => exact g.weaken (by omega)
  | step hp hq ne _ ih =>
    rw [Nat.add_assoc]
    exact .step hp hq ne (ih g)

theorem Hop.single (A : Board) (hp : inside n p) (hq : inside n q) (ne : p ≠ q) :
    Hop n A (swap p q A) p q (dist p q+1) :=
  .step hp hq ne (.stop (d:=0) hq)

theorem Hop.labels (h : Hop n A B p q d) (g : Board) :
    Hop n (fun x => g (A x)) (fun x => g (B x)) p q d := by
  induction h with
  | stop hp => exact .stop hp
  | step hp hq ne _ ih => exact .step hp hq ne ih

theorem Hop.wrap (h : Hop n A id q q d) (i : Inj A) (hp : inside n p)
    (hq : inside n q) (ne : p ≠ q) (ap : A p=p) (aq : A q=q) :
    Hop n A id p p (dist p q+1 + d + (dist q p+1)) := by
  have mid := h.labels (exchange p q)
  change Hop n (rename p q A) (swap p q id) q q d at mid
  have t := at_input i p q
  rw [ap,aq] at t
  have b : Hop n (swap p q A) (swap p q id) q q d := by
    rw [t]; exact mid
  have back := Hop.single (swap p q id) hq hp (Ne.symm ne)
  rw [swap_comm q p,swap_twice] at back
  exact ((Hop.single A hp hq ne).trans b).trans back

theorem dist_pos (ne : p ≠ q) : 1 ≤ dist p q := by
  by_cases h : 1 ≤ dist p q
  · exact h
  unfold dist at h
  exact False.elim (ne (Prod.ext (by omega) (by omega)))

theorem whole_spot (hp : inside n p) (v : Nat) :
    Whole n (fun z => if z=p then v else 0) = v := by
  have top := pick_one (square_sep n) p v
  obtain ⟨i,hi,e⟩ := square_hit hp
  have a := value_below (F:=fun j => if square n j=p then v else 0) i hi
  dsimp only at a
  rw [e,if_pos rfl] at a
  exact Nat.le_antisymm top a

theorem md_open (hp : inside n p) (hq : inside n q) (ne : p ≠ q) :
    md n (swap p q A) q ≤ md n A p + dist p q := by
  have c := whole_spot hp (dist p (A q))
  have d := whole_spot hq (dist q (A q))
  have u : md n (swap p q A) q + Whole n (fun z => if z=q then dist q (A q) else 0)
      ≤ md n A p + Whole n (fun z => if z=p then dist p (A q) else 0) := by
    unfold md Whole
    rw [←total_add,←total_add]
    apply total_mono
    intro j _
    by_cases e : square n j = p
    · simp [e,ne,swap]
    by_cases f : square n j = q
    · simp [f,Ne.symm ne]
    simp [e,f,sw_away _ e f]
  rw [c,d] at u
  have := tri p q (A q)
  omega

theorem md_pay (hq : inside n q) (ne : p ≠ q) (want : A q = p) :
    md n (swap p q A) q + dist p q ≤ md n A p := by
  rw [←whole_spot hq (dist p q)]
  unfold md Whole
  rw [←total_add]
  apply total_mono
  intro i _
  by_cases e : square n i=p
  · simp [e,ne,swap,want,dist]
  by_cases f : square n i=q
  · simp [f,Ne.symm ne,want,dist_symm q p]
  simp [e,f,sw_away _ e f]

theorem md_fixed (hp : A p=p) (hq : A q=q) : md n A p = md n A q := by
  apply total_change
  intro i _
  by_cases u : square n i = p
  · simp [u,hp,dist]
  by_cases v : square n i = q
  · simp [v,hq,dist]
  simp [u,v]

structure Regular (n : Nat) (A : Board) : Prop where
  inj : Inj A
  ok : Closed n A
  board : IsBoard n A

theorem Regular.sw (u : Regular n A) (hp : inside n p) (hq : inside n q) :
    Regular n (swap p q A) := ⟨Inj.swap u.inj p q,u.ok.swap hp hq,u.board.sw hp hq⟩

-- 处于尚未走完的循环时，标号 p 的牌为当前空格。每一步固定一个目标。
theorem close (u : Regular n A) (hp : inside n p) (hq : inside n q) (blank : A q=p) :
    ∃ B d, Regular n B ∧ B p=p ∧ B q=q ∧ (∀ z, A z=z → B z=z) ∧
      Hop n A B q p d ∧ d + 2*md n B p ≤ 2*md n A q := by
  generalize mm : md n A q = m
  induction m using Nat.strongInductionOn generalizing A q with
  | ind m ih =>
    by_cases eq : q=p
    · subst q; exact ⟨A,0,u,blank,blank,fun _ e => e,.stop hp,by omega⟩
    obtain ⟨r,hr,ar⟩ := u.board.onto q hq
    have qr : q ≠ r := by intro e; subst r; exact eq (ar.symm.trans blank)
    have bill := md_pay hr qr ar
    have pos := dist_pos qr
    have aq : swap q r A q = q := (sw_left _ _ _).trans ar
    have br : swap q r A r = p := (sw_right _ _ _).trans blank
    obtain ⟨B,d,w,bp,_,keep,h,cost⟩ := ih (md n (swap q r A) r)
      (by omega) (u.sw hq hr) hr br rfl
    refine ⟨B,dist q r+1+d,w,bp,keep q aq,?_,.step hq hr qr h,by omega⟩
    intro z az
    have zq : z≠q := by intro e; subst z; exact eq (az.symm.trans blank)
    have zr : z≠r := by intro e; subst z; exact qr (ar.symm.trans az)
    exact keep z ((sw_away A zq zr).trans az)

end ExactShift

namespace ExactShift
open SlideCore SlideCore.Finishing Freight SharedLine Lane
variable {n d e : Nat} {p q r a b y : Cell} {A B C : Board}

-- 从固定点 p 进入含坏格 y 的循环，并在 p 处闭合。
theorem ring (u : Regular n A) (hp : inside n p) (ap : A p=p) (ne : A y≠y) :
    ∃ B d, Regular n B ∧ B p=p ∧ B y=y ∧ (∀ z, A z=z → B z=z) ∧
      Hop n A B p p d ∧ d + 2*md n B y ≤ 2*md n A p + 4*dist p y := by
  have hy := u.ok _ ne
  have py : p≠y := by intro e; subst y; contradiction
  have pos := dist_pos py
  have bp : swap p y A y=p := (sw_right _ _ _).trans ap
  obtain ⟨B,d,w,bp,byy,keep,run,cost⟩ := close (u.sw hp hy) hp hy bp
  refine ⟨B,dist p y+1+d,w,bp,byy,?_,.step hp hy py run,?_⟩
  · intro z az
    by_cases zp : z=p
    · subst z; exact bp
    have zy : z ≠ y := by intro ez; subst z; contradiction
    exact keep z ((sw_away A zp zy).trans az)
  · have := md_open (A:=A) hp hy py
    rw [←md_fixed bp byy]; omega

-- 底点 b 可任意指定。其余格用带空隙的行序编号，跨行时足以抵消回到下一行的代价。
def order (n : Nat) (b p : Cell) := if p=b then 0 else 2*n + rowRank n p
def bound (n : Nat) := 2*n+2*(n*n)

theorem order_le (hp : inside n p) (b : Cell) : order n b p ≤ bound n := by
  have h := rank_le hp
  unfold order bound
  split <;> omega

theorem order_bill (hp : inside n p) (hy : inside n y) (yb : y≠b)
    (le : order n b p ≤ order n b y) : order n b p + dist p y ≤ order n b y := by
  unfold order at le ⊢
  rw [if_neg yb] at le ⊢
  by_cases pb : p=b
  · rw [if_pos pb]
    have := dist_cap hp hy
    omega
  rw [if_neg pb] at le ⊢
  have := rank_dist hp hy (by omega)
  omega

theorem anchored (u : Regular n A) (hp : inside n p) (ap : A p=p) (ab : A b=b)
    (low : ∀ y, A y≠y → order n b p ≤ order n b y) :
    Hop n A id p p (2*md n A p + 8*(bound n-order n b p)) := by
  generalize mm : bound n-order n b p = m
  induction m using Nat.strongInductionOn generalizing A p with
  | ind m ih =>
    by_cases done : A=id
    · subst A; exact .stop hp
    have fresh : ∃ y, A y≠y := by
      apply Classical.byContradiction
      intro no
      exact done (funext (fun y => Classical.byContradiction (fun h => no ⟨y,h⟩)))
    obtain ⟨y,ne,least⟩ := minimum (order n b) fresh
    have hy := u.ok _ ne
    have py : p≠y := by intro e; subst y; contradiction
    have yb : y≠b := by intro e; subst y; contradiction
    have pos := dist_pos py
    have ceiling := order_le hy b
    have bill := order_bill hp hy yb (low y ne)
    obtain ⟨B,d,w,bp,byy,keep,run,cost⟩ := ring u hp ap ne
    have next := ih (bound n-order n b y) (by omega) w hy byy (keep b ab)
      (fun z bad => least z (fun e => bad (keep z e))) rfl
    have mid := next.wrap w.inj hp hy py bp byy
    refine (run.trans mid).weaken ?_
    rw [dist_symm y p];omega

theorem nominal (u : Regular n A) (hp : inside n p) (ap : A p=p) :
    Hop n A id p p (2*md n A p + 16*n + 16*(n*n)) := by
  have h := anchored u hp ap ap (fun _ _ => by simp [order])
  apply h.weaken
  unfold bound
  have := Nat.zero_le (n*n)
  omega

#print axioms nominal
end ExactShift

