-- 折叠分组的粗细距离统一上界。
import sparse.CrossAtlas
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open Rated.Mixed
open Rated (Mesh cornerAt)

variable {C E : Cell}

def Aligned (p : Pieces (k*D) h) : Prop :=
  ∀ i, i≤h → (∃ t, p.side i=D*t) ∨ ∃ t, D=p.side i*t

theorem near_mod (sd : 0<d) (_Dp : 0<D) (div : D=d*t) (e : x/d=y/d) :
    x/D=y/D ∧ x%D≤y%D+d := by
  have h : x/D=y/D := by rw [div,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,e]
  have p := Nat.mod_lt x sd
  have l := Nat.mod_add_div x d
  rw [e] at l
  have a := Nat.mod_add_div x D
  rw [h] at a
  have := Nat.mod_add_div y d
  have := Nat.mod_add_div y D
  exact ⟨h,by omega⟩

theorem small_cell (sd : 0<d) (dp : 0<D) (div : D=d*t)
    (a : C.1/d=E.1/d) (b : C.2/d=E.2/d) :
    face D C=face D E ∧ stripe D C≤stripe D E+2*(D*d) := by
  obtain ⟨u,x⟩ := near_mod sd dp div a
  obtain ⟨v,y⟩ := near_mod sd dp div b
  refine ⟨Prod.ext u v,?_⟩
  have m := Nat.mul_le_mul_right D x
  rw [Nat.add_mul,Nat.mul_comm d D] at m
  have l := Nat.mul_le_mul_right d (show 1≤D from dp)
  rw [Nat.one_mul] at l
  unfold stripe block;omega

theorem fine_charge (m : x≤y+2*(D*d)) (l : y≤x+2*(D*d)) (k i b s : Nat) :
    norm (block b i (squash k i x*s)) (block b i (squash k i y*s)) ≤ 2*s*D*d := by
  have a := Nat.mul_le_mul_right s m
  have u := Nat.mul_le_mul_right s l
  have w : 2*(D*d)*s=2*s*D*d := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [Nat.add_mul,w] at a u
  unfold norm block squash
  split <;>omega

theorem tiny (sd : 0<d) (dp : 0<D) (div : D=d*t)
    (a : C.1/d=E.1/d) (c : C.2/d=E.2/d) (p : Cell) (k b s r : Nat) :
    dist (base k b s (face D C) (residue p r (stripe D C)))
      (base k b s (face D E) (residue p r (stripe D E))) ≤ 2*(2*s*D*d) := by
  obtain ⟨face_eq,first⟩ := small_cell sd dp div a c
  have second := (small_cell sd dp div a.symm c.symm).2
  rw [face_eq]
  simp only [base,cornerAt,Rated.Mixed.stamp,residue]
  split
  · have u := fine_charge first second k (face D E).2 b s
    simp only [dist,norm] at u ⊢;omega
  have u := fine_charge first second k (face D E).1 b s
  simp only [dist,norm] at u ⊢;omega

theorem large_cell (sd : 0<d) (div : d=D*t)
    (a : C.1/d=E.1/d) (c : C.2/d=E.2/d) (mesh : Mesh k b R s) (sq : D*D=R)
    (size : b≤2*R*s) {X Y : Cell} (u : inside R X) (v : inside R Y) :
    dist (base k b s (face D C) X) (base k b s (face D E) Y) ≤ 2*(2*s*D*d) := by
  subst d
  have tp : 0<t := Nat.pos_of_mul_pos_left sd
  rw [←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at a c
  have m := stamp_lt k (face D C) u
  have l := stamp_lt k (face D E) v
  obtain ⟨d1,s1⟩ := region_axis (i:=C.1/D) tp (mesh.small m.1)
  obtain ⟨d2,s2⟩ := region_axis (i:=C.2/D) tp (mesh.small m.2)
  obtain ⟨e1,t1⟩ := region_axis (i:=E.1/D) tp (mesh.small l.1)
  obtain ⟨e2,t2⟩ := region_axis (i:=E.2/D) tp (mesh.small l.2)
  have price : t*b≤2*s*D*(D*t) := by
    refine Nat.le_trans (Nat.mul_le_mul_left t size) (Nat.le_of_eq ?_)
    rw [←sq];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 price)
  unfold base cornerAt
  dsimp only [face] at d1 d2 e1 e2 ⊢
  rw [d1,d2,e1,e2,a,c]
  exact Rated.base_box _ _ s1 s2 t1 t2

theorem minor_good (pin : Pin R) (xr : x<R) (t : Nat) :
    inside R (residue pin.atPoint t x) := by
  unfold residue;split
  · exact ⟨pin.good.1,xr⟩
  exact ⟨xr,pin.good.2⟩

theorem Atlas.near (z : Atlas k D R G Z) {p : Pieces (k*D) h} (align : Aligned p)
    (mesh : Mesh k b R s) (size : b≤2*R*s) (ih : i≤h) (eq : p.reduce i C=p.reduce i E)
    (pin : Pin R) (r : Nat) :
    dist (base k b s (face D C) (residue pin.atPoint r (stripe D C)))
      (base k b s (face D E) (residue pin.atPoint r (stripe D E))) ≤ 2*(2*s*D*p.side i) := by
  obtain ⟨a,c⟩ := Prod.mk.inj eq
  rcases align i ih with ⟨t,div⟩|⟨t,div⟩
  · exact large_cell (p.size i ih) div a c mesh z.sq size (minor_good pin (z.stripe_ok C) r)
      (minor_good pin (z.stripe_ok E) r)
  exact tiny (p.size i ih) z.pos div a c pin.atPoint k b s r

#print axioms Atlas.near
end Ticket.Fold

