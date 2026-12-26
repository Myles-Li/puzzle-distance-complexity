-- SPDX-License-Identifier: MIT
-- 两圈相交仅在隔列点上，因此一枚牌若连续动两次一定不折返。
import PayerShape
open ClearRows
namespace Geo.Payer

structure Space (n k : Nat) : Prop where
  positive : 1≤k
  wide : 4*k+3≤n

variable {n k : Nat} (z : Space n k)

theorem Space.fit (z : Space n k) {v : XY} (h : area n k v) : InBoard n v := by
  have a := z.positive
  have b := z.wide
  unfold area at h
  unfold InBoard
  omega

theorem Space.bottom (z : Space n k) (i : Fin k) :
    1<4*(i.val:Int)+6 ∧ 4*(i.val:Int)+6<(n:Int) := by
  have b := z.wide
  omega

theorem port_area (n : Nat) (i : Fin k) : area n k (entry n i.val) := by
  simp only [area,entry]
  omega

theorem first_area {i : Nat} (hi : i<12*k-2) : area n k (first n k i) := by
  have b := first_bounds (n:=n) hi
  unfold area
  omega

def primary (z : Space n k) : Ring n where
  count := 12*k-2
  positive := by have := z.positive;omega
  point := first n k
  fit := fun _ hi => z.fit (first_area hi)
  simple := fun _ _ _ _ => first_unique
  link := fun _ hi => first_link hi

def secondary (z : Space n k) : Ring n where
  count := 8*k+8
  positive := by omega
  point := second n k
  fit := fun _ hi => z.fit (second_bounds hi).1
  simple := fun _ _ hi hj => second_unique hi hj
  link := fun _ hi => second_link z.positive hi

theorem first_in {v : XY} (h : (primary z).Image v) : area n k v := by
  obtain ⟨i,hi,rfl⟩ := h
  exact first_area hi

theorem second_in {v : XY} (h : (secondary z).Image v) : area n k v := by
  obtain ⟨i,hi,rfl⟩ := h
  exact (second_bounds hi).1

theorem crossing {v : XY} (f : (primary z).Image v) (s : (secondary z).Image v) :
    v.1=(n:Int)-2 ∧ v.2%2=1 := by
  obtain ⟨i,hi,e⟩ := f
  obtain ⟨j,hj,g⟩ := s
  have a := first_bounds (n:=n) (i:=i) (k:=k) hi
  have b := second_bounds (n:=n) (i:=j) (k:=k) hj
  change first n k i=v at e
  change second n k j=v at g
  rw [e] at a
  rw [g] at b
  have r := b.2.2 a.1 a.2.2.1 a.2.2.2.1
  exact ⟨r,a.2.2.2.2 r⟩

theorem not_both {v w : XY} (f : (primary z).Image v) (s : (secondary z).Image v)
    (g : (primary z).Image w) (t : (secondary z).Image w) : ¬ Adj v w := by
  have a := crossing z f s
  have b := crossing z g t
  unfold Adj
  omega

theorem skips1 (i : Fin k) : ¬(primary z).Image (entry n i.val) := by
  rintro ⟨j,_,hit⟩
  exact first_no_gate hit

theorem skips2 (i : Fin k) : ¬(secondary z).Image (entry n i.val) := by
  rintro ⟨j,hj,hit⟩
  have b := (second_bounds (n:=n) (i:=j) (k:=k) hj).2.1
  change second n k j=entry n i.val at hit
  rw [hit] at b
  simp only [entry] at b
  omega

theorem first_port (i : Fin k) :
    let a := 8*i.val+4
    a<(primary z).count ∧ (primary z).point a=below n i.val ∧
    (primary z).point ((primary z).next a)=cross n i.val := by
  have pos := z.positive
  simp only [Ring.next,primary]
  rw [if_pos (by omega : 8*i.val+4+1<12*k-2)]
  refine ⟨by omega,?_,?_⟩
  all_goals
    unfold first
    dsimp only
    repeat' first | split | (simp only [below,cross,Prod.mk.injEq,true_and,and_true] <;> omega)

theorem second_port (i : Fin k) :
    let b := 4*i.val+3
    b<(secondary z).count ∧ (secondary z).point b=cross n i.val ∧
    (secondary z).point ((secondary z).next b)=near n i.val := by
  simp only [Ring.next,secondary]
  rw [if_pos (by omega : 4*i.val+3+1<8*k+8)]
  refine ⟨by omega,?_,?_⟩
  all_goals
    rw [second,if_pos (by omega)]
    simp only [cross,near,Prod.mk.injEq,true_and]
    omega

#print axioms primary
#print axioms secondary
#print axioms crossing
#print axioms first_port
#print axioms second_port
end Geo.Payer
