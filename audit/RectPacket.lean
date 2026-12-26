-- SPDX-License-Identifier: MIT
-- 对合拆成一对共轭的对合。若换位个数为奇，保留一个实际换位。
import RectInvol
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Rect
open P
variable {n : Nat} {X : Type} [DecidableEq X]

theorem sw_hold (p : P X) {x y : X} (hx : p x=x) (hy : p y=y) :
    p*sw x y=sw x y*p := by rw [sw_comm,hx,hy]

theorem sw_disjoint {a b x y : X} (ab : a≠b) (yx : y≠x) (ay : a≠y) :
    let d := sw x a*sw y b
    comm (sw x y) d=sw a b*sw x y := by
  intro d
  have da : d a=x := by simp [d,sw_other ay ab]
  have db : d b=y := by simp [d,sw_other yx (Ne.symm ay)]
  have h := sw_comm d a b
  rw [da,db] at h
  change d.rev*sw x y*d*sw x y=sw a b*sw x y
  rw [assoc d.rev,← h,rev_cancel_assoc]

theorem packet (p : P (Fin n)) (hp : Invol p) (root : Fin n) :
    ∃ (a b : P (Fin n)) (u v : Fin n),
      p=comm a b * sw u v ∧ Cover p a ∧ Cover p b ∧ Cover p (sw u v) ∧
      (u≠v → a u=u ∧ a v=v ∧ b u=u ∧ b v=v) := by
  generalize he : support p=k
  induction k using Nat.strongInductionOn generalizing p with
  | ind k ih =>
    by_cases triv : ∀ i, p i=i
    · have ep : p=1 := P.ext triv
      refine ⟨1,1,root,root,by simp [comm,ep],fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
      · intro i _; simp
      · intro h; exact False.elim (h rfl)
    have ex : ∃ x, p x≠x := Classical.byContradiction
      (fun h => triv (fun i => Classical.byContradiction (fun e => h ⟨i,e⟩)))
    obtain ⟨x,hx⟩ := ex
    let y := p x
    have yx : y≠x := hx
    have py : p y=x := hp x
    let q := sw x y*p
    have qx : q x=x := (peel hx).1
    have qy : q y=y := by simp [q,py]
    have hpq : Cover p q := (peel hx).2.1
    have hxy : Cover p (sw x y) := by
      intro i hi
      have e := hpq i hi
      change sw x y (p i)=i at e
      rw [hi] at e; exact e
    have pass : p * sw x y = sw x y * p := by
      rw [sw_comm,py]
      exact congrArg (fun a => a * p) (sw_symm y x)
    have qp : q*sw x y=p := by
      change sw x y*p*sw x y=p
      rw [assoc,pass,← assoc,sw_sq,one_mul]
    have inv : Invol q := by
      intro i
      have e : q*q=1 := by
        change q*(sw x y*p)=1
        rw [← assoc,qp]
        exact P.ext hp
      exact congrArg (fun t : P (Fin n) => t i) e
    have sk : support q<k := by rw [← he]; exact smaller hx qx hpq
    obtain ⟨a,b,u,v,hab,ca,cb,ct,unt⟩ := ih _ sk q inv rfl
    have ha : Cover p a := fun i hi => ca i (hpq i hi)
    have hb : Cover p b := fun i hi => cb i (hpq i hi)
    by_cases eq : u=v
    · subst v
      rw [sw_diag,mul_one] at hab
      exact ⟨a,b,x,y,by rw [← hab,qp],ha,hb,hxy,fun _ => ⟨ca x qx,ca y qy,cb x qx,cb y qy⟩⟩
    have tu : sw u v u≠u := by rw [sw_left]; exact Ne.symm eq
    have tv : sw u v v≠v := by rw [sw_right]; exact eq
    have uy : u≠y := by intro e; subst u; exact tu (ct y qy)
    obtain ⟨au,av,bu,bv⟩ := unt eq
    let c := sw x y
    let d := sw x u * sw y v
    have ac : a*c=c*a := sw_hold a (ca x qx) (ca y qy)
    have bc : b*c=c*b := sw_hold b (cb x qx) (cb y qy)
    have ad : a*d=d*a := by
      change a*(sw x u * sw y v)=(sw x u * sw y v)*a
      rw [← assoc,sw_hold a (ca x qx) au,assoc,sw_hold a (ca y qy) av,← assoc]
    have bd : b*d=d*b := by
      change b*(sw x u * sw y v)=(sw x u * sw y v)*b
      rw [← assoc,sw_hold b (cb x qx) bu,assoc,sw_hold b (cb y qy) bv,← assoc]
    have cd : comm c d=sw u v*sw x y := sw_disjoint eq yx uy
    have hc : Cover p (a*c) := by
      intro i hi
      rw [mul_apply,show c i=i from hxy i hi,ha i hi]
    have hd : Cover p (b*d) := by
      intro i hi
      have hu : i≠u := by intro e; subst i; exact tu (ct u (hpq u hi))
      have hv : i≠v := by intro e; subst i; exact tv (ct v (hpq v hi))
      have ix : i≠x := by intro e; subst i; exact hx hi
      have iy : i≠y := by intro e; subst i; exact yx (hi.symm.trans py)
      simp [d,sw_other iy hv,sw_other ix hu,hb i hi]
    refine ⟨a*c,b*d,x,x,?_,hc,hd,fun i _ => by simp,fun bad => False.elim (bad rfl)⟩
    rw [sw_diag,mul_one,join a b c d ac ad bc bd,cd,← assoc,← hab,qp]

end Rect
#print axioms Rect.packet
