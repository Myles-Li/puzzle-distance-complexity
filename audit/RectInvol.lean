-- SPDX-License-Identifier: MIT
-- 去掉一个活动点并交换因子，构造两个对合。对合成对打包为一个交换子。
import RectCore
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Rect
open P
variable {n : Nat} {X : Type}

def Invol (p : P X) := ∀ i, p (p i)=i
def Fix (p : P X) (x : X) := p x=x
def Cover (p q : P X) := ∀ x, p x=x → q x=x
def support (p : P (Fin n)) := total n (fun i => if p i=i then 0 else 1)

theorem fix_rev {p : P X} {x : X} (h : p x=x) : p.rev x=x := by
  exact p.inj (by simp [h])
theorem rev_fix {p : P X} {x : X} (h : p.rev x=x) : p x=x := fix_rev (p:=p.rev) h

theorem smaller {p q : P (Fin n)} {a : Fin n}
    (ha : p a≠a) (hq : q a=a) (h : Cover p q) : support q<support p := by
  unfold support
  apply total_lt _ a
  · simp [hq,ha]
  · intro i
    by_cases e : p i=i
    · simp [e,h i e]
    simp only [if_neg e]
    split <;> omega

-- 去掉 a 这个活动点，且不动任何原来固定的点。
theorem peel {p : P (Fin n)} {a : Fin n} (ha : p a≠a) :
    let q := sw a (p a)*p
    q a=a ∧ Cover p q ∧ q≠p := by
  refine ⟨by simp,?_,?_⟩
  · intro i hi
    have e : i≠a := by intro d; subst i; exact ha hi
    have f : i≠p a := by intro d; exact e (p.inj (hi.trans d))
    simp [hi,sw_other e f]
  · intro he
    have h := congrArg (fun t : P (Fin n) => t a) he
    simp [ha,Ne.symm ha] at h

-- 右因子特意固定给定点。翻转去点后的排列，使另一因子固定新邻点。
theorem factors (p : P (Fin n)) (root : Fin n) :
    ∃ a b : P (Fin n), p=a*b ∧ Invol a ∧ Invol b ∧
       Cover p a ∧ Cover p b ∧ b root=root := by
  generalize he : support p=k
  induction k using Nat.strongInductionOn generalizing p root with
  | ind k ih =>
    by_cases triv : ∀ i, p i=i
    · have ep : p=1 := P.ext triv
      refine ⟨1,1,ep,fun _ => rfl,fun _ => rfl,?_,?_,rfl⟩ <;> exact fun _ _ => rfl
    have ex : ∃ x, p x≠x := Classical.byContradiction
      (fun h => triv (fun i => Classical.byContradiction (fun e => h ⟨i,e⟩)))
    have pick : ∃ x, p x≠x ∧ (root=x ∨ p root=root) := by
      by_cases er : p root=root
      · obtain ⟨x,hx⟩ := ex
        exact ⟨x,hx,Or.inr er⟩
      exact ⟨root,er,Or.inl rfl⟩
    obtain ⟨x,hx,er⟩ := pick
    let y := p x
    let q := sw x y*p
    have hq : q x=x := (peel hx).1
    have hpq : Cover p q := (peel hx).2.1
    have sk : support q.rev<k := by
      rw [← he]
      exact smaller hx (fix_rev hq) (fun i eq => fix_rev (hpq i eq))
    obtain ⟨b,a,hab,hb,ha,cb,ca,ay⟩ := ih _ sk q.rev y rfl
    have ax : a x=x := ca x (fix_rev hq)
    have swapc : Invol (sw x y*a) := by
      intro i
      have ce : a*sw x y=sw x y*a := by rw [sw_comm,ax,ay]
      have h : a (sw x y (a i))=sw x y (a (a i)) := congrArg (fun t : P (Fin n) => t (a i)) ce
      simp only [mul_apply,h,ha i,sw_twice]
    have be : b.rev=b := P.ext (fun i => b.inj (by rw [apply_rev,hb i]))
    have ae : a.rev=a := P.ext (fun i => a.inj (by rw [apply_rev,ha i]))
    have pq : p=sw x y*q := by
      change p=sw x y*(sw x y*p)
      rw [← assoc,sw_sq,one_mul]
    refine ⟨sw x y*a,b,?_,swapc,hb,?_,?_,?_⟩
    · have e : q=a*b := by
        have he := congrArg P.rev hab
        simpa only [rev_rev,rev_mul,ae,be] using he
      rw [pq,e,assoc]
    · intro i hi
      rw [mul_apply,ca i (fix_rev (hpq i hi))]
      have eq := hpq i hi
      change sw x y (p i)=i at eq
      rw [hi] at eq
      exact eq
    · exact fun i hi => cb i (fix_rev (hpq i hi))
    · cases er with
      | inl e => subst root; exact cb x (fix_rev hq)
      | inr e => exact cb root (fix_rev (hpq root e))

def comm (a b : P X) := b.rev * a.rev * b * a

-- 对于不相交的两部分，两个交换子可以逐项并到一个交换子里。
theorem join (a b c d : P X)
    (ac : a*c=c*a) (ad : a*d=d*a) (bc : b*c=c*b) (bd : b*d=d*b) :
    comm (a*c) (b*d) = comm a b * comm c d := by
  have revpass (p q : P X) (h : p*q=q*p) : p.rev*q=q*p.rev := by
    apply mul_cancel_left p
    rw [cancel_rev_assoc,← assoc p q,h,assoc,cancel_rev,mul_one]
  have db := congrArg P.rev bd
  have da := congrArg P.rev ad
  have ca := congrArg P.rev ac
  simp only [rev_mul] at db da ca
  have dc := revpass d b bd.symm
  have de := revpass d a ad.symm
  have cf := revpass c b bc.symm
  have cg := revpass c a ac.symm
  unfold comm
  rw [rev_mul,rev_mul]
  calc
    _ = b.rev*d.rev*a.rev*c.rev*b*d*a*c := by
          rw [db,ca]; rfl
    _ = b.rev*a.rev*d.rev*c.rev*b*d*a*c := by rw [assoc b.rev d.rev,da,← assoc]
    _ = b.rev*a.rev*d.rev*b*c.rev*d*a*c := by rw [assoc _ c.rev,cf,← assoc]
    _ = b.rev*a.rev*b*d.rev*c.rev*d*a*c := by rw [assoc _ d.rev,dc,← assoc]
    _ = b.rev*a.rev*b*d.rev*c.rev*a*d*c := by rw [assoc _ d a,←ad,← assoc]
    _ = b.rev*a.rev*b*d.rev*a*c.rev*d*c := by rw [assoc _ c.rev a,cg,← assoc]
    _ = b.rev*a.rev*b*a*d.rev*c.rev*d*c := by rw [assoc _ d.rev a,de,← assoc]
    _ = _ := rfl

end Rect
#print axioms Rect.factors
#print axioms Rect.join
