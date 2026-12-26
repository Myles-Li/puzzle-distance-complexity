-- SPDX-License-Identifier: MIT
-- 三个完全不影响边长的变量只靠预算无法分离所有单取与双取。
import CutPieces
set_option maxHeartbeats 1300000
namespace LiteralLength
variable {F : Field} {i j k t s : Nat} {a : Int}

theorem leading_zero (h : leading F i s=0) : coeff F i s=0 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [leading] at h
    by_cases p : useBit (F s) i=1
    · rw [if_pos p] at h;omega
    rw [if_neg p] at h
    rw [coeff,ih h,bit_off _ _ _ p,Int.add_zero]

theorem lead_diff (ne : i≠j) (p : 0<leading F i s) : leading F i s≠leading F j s := by
  induction s with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ s ih =>
    rw [leading] at p
    rw [leading,leading]
    have u := leading_le F i s
    have v := leading_le F j s
    have off := one_wire (F s) ne (by omega : i≠i+j+1) (by omega : j≠i+j+1)
    split
    · split <;>omega
    rename_i x
    rw [if_neg x] at p
    have := ih p
    split <;>omega

theorem clash (s : Nat) (F : Field) {h : Nat → Prop}
    (p : ∀ i j k, h i → h j → h k → j≠k →
      a*read F s i < a*read F s j+a*read F s k)
    (hi : h i) (hj : h j) (hk : h k) (ij : i≠j) (ik : i≠k) (jk : j≠k) : False := by
  have pos (x : Nat) (hx : h x) : 0<a*read F s x := by
    by_cases e : i=x
    · have := p j j x hj hj hx (by omega); omega
    have := p i i x hi hi hx e;omega
  have live (x : Nat) (hx : h x) : 0<leading F x s := by
    by_cases e : leading F x s=0
    · have := pos x hx
      rw [read,leading_zero e,Int.mul_zero] at this
      omega
    omega
  have impossible (x y z : Nat) (hx : h x) (hy : h y) (hz : h z)
      (o : leading F x s<leading F y s) (q : leading F y s<leading F z s) : False := by
    have g := p z x y hz hx hy (by intro e;subst x;omega)
    have u := pos x hx
    have v := pos y hy
    have w := pos z hz
    have big := Nat.mul_le_mul_left a.natAbs (Nat.le_of_lt (dominate o q))
    rw [Nat.mul_add,←Int.natAbs_mul,←Int.natAbs_mul,←Int.natAbs_mul] at big
    unfold read at g u v w
    omega
  have d := lead_diff ij (live i hi)
  have e := lead_diff ik (live i hi)
  have f := lead_diff jk (live j hj)
  by_cases xy : leading F i s<leading F j s
  · by_cases yz : leading F j s<leading F k s
    · exact impossible i j k hi hj hk xy yz
    by_cases xz : leading F i s<leading F k s
    · exact impossible i k j hi hk hj xz (by omega)
    exact impossible k i j hk hi hj (by omega) xy
  by_cases xz : leading F i s<leading F k s
  · exact impossible j i k hj hi hk (by omega) xz
  by_cases yz : leading F j s<leading F k s
  · exact impossible j k i hj hk hi yz (by omega)
  exact impossible k j i hk hj hi (by omega) (by omega)

end LiteralLength
#print axioms LiteralLength.clash
namespace LiteralLength
def all : Nat → List Nat
  | 0 => []
  | n+1 => n::all n

theorem full_group (n : Nat) : Group 0 n n (all n) := by
  induction n with
  | zero => exact group_nil _ _
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    rw [all]
    refine ⟨by rw [List.length_cons,a],⟨fun e => Nat.lt_irrefl _ (h _ e).2,b⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with e|e
    · omega
    have := h z e;omega

namespace Query
variable {X : Query} {q r t : Nat}

theorem high_all (h : t≤X.m) (i : Nat) (hi : t≤i) (pi : i<X.m) :
    Group 0 X.m (t+1) (i::all t) := by
  have a := Group.widen (full_group t) h
  refine ⟨by rw [List.length_cons,a.1],⟨fun e => ?_,a.2.1⟩,?_⟩
  · have := (full_group t).2.2 i e;omega
  intro j hj
  rcases List.mem_cons.mp hj with e|e
  · omega
  exact a.2.2 j e

theorem high_pair (h : t≤X.m) (i j : Nat) (hi : t≤i) (pi : i<X.m)
    (hj : t≤j) (pj : j<X.m) (ne : i≠j) :
    Group 0 X.m (t+1+1) (i::j::all t) := by
  have a := high_all h j hj pj
  refine ⟨by rw [List.length_cons,a.1],⟨fun e => ?_,a.2.1⟩,?_⟩
  · have := (full_group t).2.2 i ((List.mem_cons.mp e).resolve_left ne);omega
  intro z hz
  rcases List.mem_cons.mp hz with e|e
  · omega
  exact a.2.2 z e

end Query
end LiteralLength
namespace LiteralLength.Query
variable {X : Query} {q t : Nat}

structure Arranged (X : Query) (q : Nat) : Prop where
  count : q≤X.m
  active : Ordered X.F X.s q
  silent : ∀ i, q≤i → i<X.m → read X.F X.s i=0

theorem Arranged.few (p : Arranged X q) (cross : X.Cross (t+1)) (room : t+3≤X.m) :
    X.m≤q+2 := by
  by_cases large : X.m≤q+2
  · exact large
  let H := fun i : Nat => t≤i ∧ q≤i ∧ i<X.m
  have ok : t≤X.m := by omega
  have bad (i j k : Nat) (hi : H i) (hj : H j) (hk : H k) (ne : j≠k) :
      (-X.b)*read X.G X.u i < (-X.b)*read X.G X.u j+(-X.b)*read X.G X.u k := by
    have a := high_all ok i hi.1 hi.2.2
    have d := high_pair ok j k hj.1 hj.2.2 hk.1 hk.2.2 ne
    have c := cross _ _ a d
    simp only [test,side,budget,value,Int.mul_add,p.silent i hi.2.1 hi.2.2,
      p.silent j hj.2.1 hj.2.2,p.silent k hk.2.1 hk.2.2,Int.zero_add] at c
    simp only [Int.neg_mul]
    omega
  exact False.elim (clash X.u X.G (h:=H) bad
    (by dsimp only [H];omega : H (X.m-3)) (by dsimp only [H];omega : H (X.m-2))
    (by dsimp only [H];omega : H (X.m-1)) (by omega) (by omega) (by omega))

end LiteralLength.Query
#print axioms LiteralLength.Query.Arranged.few
