-- SPDX-License-Identifier: MIT
-- 半转最大位移盘。空格归到左上，两个中央格承担不规定的奇偶修正。
-- 逐点用真实双交换构造其余位置，无须把滑块可达性充分判据作为假设。
import models.MedianCost
namespace Freight
open SlideCore SharedLine SharedGrid
variable {n m : Nat} {A : Board} {p q u v : Cell}

def origin : Cell := (0,0)
def spin (n : Nat) (p : Cell) : Cell := (n-1-p.1,n-1-p.2)
def leftPad (n : Nat) : Cell := (n/2,n/2-1)
def rightPad (n : Nat) : Cell := (n/2,n/2)

theorem spin_zero (n : Nat) : spin n origin=corner n := rfl

theorem spin_in (h : inside n p) : inside n (spin n p) := by
  unfold inside at h
  simp [inside,spin]; omega

theorem spin_inj (h : inside n p) (g : inside n q) (e : spin n p=spin n q) : p=q := by
  simp only [spin,Prod.mk.injEq] at e
  unfold inside at h g
  exact Prod.ext (by omega) (by omega)

theorem spin_dist (h : inside n p) : dist p (spin n p)=rad2 n p := by
  have line (x : Nat) (hx : x<n) : (x-(n-1-x)) + (n-1-x-x)=rad n x := by unfold rad; omega
  have r := line _ h.1
  have c := line _ h.2
  simp only [dist,spin,rad2]
  omega

def Ready (n m : Nat) (A : Board) (u v : Cell) : Prop :=
  ∀ i, i<m → square n i≠u → square n i≠v → A (square n i)=spin n (square n i)

theorem fill_step (hn : 5≤n) (hu : inside n u) (hv : inside n v)
    (au : origin≠u) (av : origin≠v) (uv : u≠v)
    (s : SlideCore.Solvable n A origin) (ready : Ready n m A u v) (lt : m<n*n) :
    ∃ B, SlideCore.Solvable n B origin ∧ Ready n (m+1) B u v := by
  let p := square n m
  have hp : inside n p := square_inside lt
  obtain ⟨l,r⟩ := s
  have perm := of_sol r
  have b : A origin=spin n origin := (Finishing.reached r).2.2
  by_cases e : p≠u ∧ p≠v ∧ A p≠spin n p
  · obtain ⟨q,hq,eq⟩ := perm.onto _ (spin_in hp)
    have op : origin≠p := fun h => e.2.2 (h ▸ b)
    have oq : origin≠q := by
      intro h
      rw [← h,b] at eq
      exact op (spin_inj r.src hp eq)
    have pq : p≠q := fun h => e.2.2 (by rw [← h] at eq; exact eq)
    have t := local_transport.2 A (Finishing.whole hn) (Finishing.here r.src)
      (Finishing.here hp) (Finishing.here hq) (Finishing.here hu) (Finishing.here hv)
      op oq au av pq uv
    refine ⟨_,⟨_,t.reverse.trans r⟩,?_⟩
    intro i hi iu iv
    rw [SlideNet.sw_fixed _ iu iv]
    by_cases same : i=m
    · subst i
      exact (SlideNet.sw_self p q A).trans eq
    have ip : square n i≠p := fun h => same (square_sep n _ _ (by omega) lt h)
    have settled := ready i (by omega) iu iv
    have iq : square n i≠q := by
      intro h
      rw [← h,settled] at eq
      exact ip (spin_inj (square_inside (by omega)) hp eq)
    rw [SlideNet.sw_fixed _ ip iq,settled]
  refine ⟨A,⟨l,r⟩,?_⟩
  intro i hi iu iv
  by_cases same : i=m
  · subst i
    exact Classical.byContradiction (fun h => e ⟨iu,iv,h⟩)
  exact ready i (by omega) iu iv

theorem filled (hn : 5≤n) (hu : inside n u) (hv : inside n v)
    (au : origin≠u) (av : origin≠v) (uv : u≠v) (up : m≤n*n) :
    ∃ B, SlideCore.Solvable n B origin ∧ Ready n m B u v := by
  induction m with
  | zero =>
    have c : inside n (corner n) := by simp [inside,corner]; omega
    have z : inside n origin := ⟨by simp [origin]; omega,by simp [origin]; omega⟩
    obtain ⟨B,r⟩ := walk_to c z (dist_cap c z) id
    exact ⟨B,⟨_,r.reverse⟩,by intro i hi; omega⟩
  | succ m ih =>
    obtain ⟨A,s,g⟩ := ih (by omega)
    exact fill_step hn hu hv au av uv s g up

theorem half_turn (hn : 5≤n) :
    ∃ A, SlideCore.Solvable n A origin ∧ Ready n (n*n) A (leftPad n) (rightPad n) := by
  refine filled hn ?_ ?_ ?_ ?_ ?_ (Nat.le_refl _)
  all_goals simp only [inside,leftPad,rightPad,origin,Ne,Prod.mk.injEq] <;> omega

#print axioms half_turn
end Freight


