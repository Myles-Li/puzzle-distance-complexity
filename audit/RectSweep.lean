-- SPDX-License-Identifier: MIT
-- 将逐牌自然坐标扫描的有界词接到有限双射的一格词上。
import RectMoves
import RectPacket
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

namespace Rect
open P
variable {m n k : Nat}

def raw (x : Grid m n) : TorusSweep.Pos := (x.1.val,x.2.val)
theorem raw_inj {x y : Grid m n} (h : raw x=raw y) : x=y :=
  Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
def castP (p : P (Fin n)) : TorusSweep.Perm n where
  f := fun j => if hj : j<n then (p ⟨j,hj⟩).val else j
  g := fun j => if hj : j<n then (p.rev ⟨j,hj⟩).val else j
  fin := by intro j hj; simp [hj]
  gin := by intro j hj; simp [hj]
  fg := by intro j hj; simp [hj]
  gf := by intro j hj; simp [hj]

theorem unpack {F : TorusSweep.Pos → TorusSweep.Pos}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (h : TorusSweep.Word m n k F) :
    ∃ p : Board m n, Steps k p ∧ ∀ x, raw (p x)=F (raw x) := by
  induction h with
  | empty => exact ⟨1,.nil,fun _ => rfl⟩
  | @row i hi =>
    let r : Fin m := ⟨i,hi⟩
    refine ⟨_,.unit (.right r hn),?_⟩
    rintro ⟨a,b⟩
    by_cases e : a=r
    · subst a; rw [R_here]; simp [raw,TorusSweep.right,r,rot]
    have ne : a.val≠i := fun h => e (Fin.ext h)
    rw [R_skip _ _ e]; simp [raw,TorusSweep.right,ne]
  | @col s j hj =>
    let c : Fin n := ⟨j,hj⟩
    cases s with
    | down =>
      refine ⟨_,.unit (.down c hm),?_⟩
      rintro ⟨a,b⟩; by_cases e : b=c
      · subst b; rw [C_here]; simp [raw,TorusSweep.column,c,rot,TorusSweep.push]
      have ne : b.val≠j := fun h => e (Fin.ext h)
      rw [C_skip _ _ e]; simp [raw,TorusSweep.column,ne]
    | up =>
      refine ⟨_,.unit (.up c hm),?_⟩
      rintro ⟨a,b⟩; by_cases e : b=c
      · subst b; rw [C_here]; simp [raw,TorusSweep.column,c,rot,TorusSweep.push,P.rev]
      have ne : b.val≠j := fun h => e (Fin.ext h)
      rw [C_skip _ _ e]; simp [raw,TorusSweep.column,ne]
  | thenDo _ _ a b =>
    obtain ⟨p,hp,ep⟩ := a
    obtain ⟨q,hq,eq⟩ := b
    exact ⟨q*p,hp.cat hq,fun x => by rw [mul_apply,eq,ep]; rfl⟩

def twin (hm : 2 ≤ m) (i : Fin m) (p : P (Fin n)) :=
  R i p * R ((rot hm).rev i) p.rev
theorem prev_ne (hm : 2 ≤ m) (i : Fin m) : (rot hm).rev i≠i := by
  intro e
  exact TorusSweep.pre_ne (s:=.down) hm i.isLt (congrArg Fin.val e)

theorem twin_eval (hm : 2 ≤ m) (i : Fin m) (p : P (Fin n)) (r : Fin m) (c : Fin n) :
    twin hm i p (r,c) =
       (r,if r=i then p c else if r=(rot hm).rev i then p.rev c else c) := by
  by_cases e : r=i
  · subst r; simp [twin,R_app,Ne.symm (prev_ne hm i)]
  simp [twin,R_app,e]

-- 先取一次向下全扫，第二次采用逆的空扫描，恰消去全局平移。
theorem scan (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (p : P (Fin n)) :
    Steps (2*n) (cols (fun _ : Fin n => rot hm) * twin hm i p) := by
  obtain ⟨F,w,ew⟩ := TorusSweep.pair_sweep (castP p) .down hm i.isLt
  obtain ⟨q,hq,eq⟩ := unpack hm hn w
  have e : q=cols (fun _ : Fin n => rot hm)*twin hm i p := by
    apply P.ext; rintro ⟨r,c⟩
    apply raw_inj
    rw [eq,mul_apply,twin_eval,cols_apply]
    change F (r.val,c.val)=_
    rw [ew _ _ r.isLt c.isLt]
    have er : r.val=i.val ↔ r=i := ⟨Fin.ext,fun h => congrArg Fin.val h⟩
    have ep : r.val=TorusSweep.previous m i.val ↔ r=(rot hm).rev i :=
      ⟨fun h => Fin.ext (a:=r) (b:=(rot hm).rev i) h,fun h => congrArg Fin.val h⟩
    simp only [er,ep]
    split
    · simp [raw,castP,rot,TorusSweep.push]
    split <;> simp [raw,castP,rot,TorusSweep.push]
  rw [← e]
  exact hq

theorem pair_cost (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (p : P (Fin n)) :
    Short (4*n) (twin hm i p) := by
  have z := scan hm hn i 1
  simp only [twin,rev_one,R_one,mul_one] at z
  have w := (scan hm hn i p).cat z.rev
  rw [rev_cancel_assoc] at w
  exact ⟨_,by omega,w⟩

theorem comm_cost (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m) (a b : P (Fin n)) :
    Short (12*n) (R i (comm a b)) := by
  have h := (pair_cost hm hn i (b.rev*a.rev)).mul
    ((pair_cost hm hn i b).mul (pair_cost hm hn i a))
  have e : twin hm i (b.rev*a.rev)*(twin hm i b*twin hm i a)=R i (comm a b) := by
    apply P.ext; rintro ⟨r,c⟩
    simp only [mul_apply,twin_eval,R_app,comm,rev_mul,rev_rev]
    by_cases h : r=i
    · simp [h]
    by_cases q : r=(rot hm).rev i <;> simp [h,q,prev_ne hm i]
  rw [e] at h
  exact h.extend (by omega)

end Rect
#print axioms Rect.unpack
#print axioms Rect.pair_cost
#print axioms Rect.comm_cost
