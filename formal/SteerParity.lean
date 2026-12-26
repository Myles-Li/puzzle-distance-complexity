-- SPDX-License-Identifier: MIT
-- 计算未固定部分中不可解的补全数。至少三格时，两块未放数字牌提供了无不动点的配对。
import SteerResult
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace BoardSpread.Steer
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n r i j : Nat} {A : Board}

theorem add_mix (n r : Nat) (A : Board) (w v : Board → Nat) :
    mix n (fun X => w X+v X) r A = mix n w r A+mix n v r A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => simp only [mix,ih,total_add]

theorem mix_fixed (h : r≤n*n) (a : Regular n A) (w : Board → Nat) (c : Nat)
    (eq : ∀ X, Regular n X → w X=c) : mix n w r A=mass r*c := by
  induction r generalizing A with
  | zero => simp only [mix,eq A a,mass,Nat.one_mul]
  | succ r ih =>
    rw [mix,mass,Nat.mul_assoc,←total_const]
    exact total_change _ (fun i hi => ih (by omega) (take_ok a h hi))

theorem mix_match (h : r≤n*n) (a : Regular n A) (w v : Board → Nat)
    (eq : ∀ X, Regular n X → w X=v X) : mix n w r A=mix n v r A := by
  induction r generalizing A with
  | zero => exact eq _ a
  | succ r ih =>
    rw [mix,mix]
    exact total_change _ (fun i hi => ih (by omega) (take_ok a h hi))

theorem renamed (r n : Nat) (A : Board) (x y : Cell) (w : Board → Nat) :
    mix n w r (rename x y A)=mix n (fun X => w (rename x y X)) r A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    rw [mix,mix]
    exact total_change _ (fun i _ => ih (take n r i A))

theorem numbers (h : r≤n*n) (lo : 3≤r) (a : Regular n A) :
    ∃ i j, i<r ∧ j<r ∧ i≠j ∧
    corner n≠A (Freight.square n i) ∧ corner n≠A (Freight.square n j) := by
  let g := fun i => A (Freight.square n i)
  have sep : Freight.Sep r g := fun _ _ hi hj eq => square_sep _ _ _ (by omega) (by omega) (a.inj eq)
  by_cases v : corner n=g 0
  · exact ⟨1,2,by omega,by omega,by decide,
      fun e => by have := sep 0 1 (by omega) (by omega) (v.symm.trans e);omega,
      fun e => by have := sep 0 2 (by omega) (by omega) (v.symm.trans e);omega⟩
  by_cases w : corner n=g 1
  · exact ⟨0,2,by omega,by omega,by decide,v,
      fun e => by have := sep 1 2 (by omega) (by omega) (w.symm.trans e);omega⟩
  exact ⟨0,1,by omega,by omega,by decide,v,w⟩

def miss (n : Nat) (X : Board) := Whole n (fun p =>
  if X p=corner n then if painted n X p=painted n id (corner n) then 0 else 1 else 0)

theorem miss_eq (hn : 5≤n) (a : Regular n A) : miss n A=1-accept n A := by
  obtain ⟨p,hp,bp⟩ := a.board.onto _ (at_goal hn)
  refine Eq.trans ?_ (whole_spot hp (1-accept n A))
  apply congrArg (Whole n)
  funext x
  by_cases b : x=p
  · subst x
    simp only [bp,if_true,accept,criterion hn a hp bp]
    split <;> rfl
  have no : A x≠corner n := fun eq => b (a.inj (eq.trans bp.symm))
  simp [no,b]

theorem half_free (hn : 5≤n) (h : r≤n*n) (lo : 3≤r) (a : Regular n A) :
    2*mix n (miss n) r A=mass r := by
  obtain ⟨i,j,hi,hj,ne,cx,cy⟩ := numbers h lo a
  let x := A (Freight.square n i)
  let y := A (Freight.square n j)
  have ix : inside n x := a.board.valid _ (square_inside (by omega : i<n*n))
  have iy : inside n y := a.board.valid _ (square_inside (by omega : j<n*n))
  have xy : x≠y := fun eq => ne (square_sep _ _ _ (by omega) (by omega) (a.inj eq))
  have same : agree n r A (rename x y A) := by
    intro t u v
    have ex : A (Freight.square n t)≠x := fun eq => by
      have := square_sep _ t i v (by omega) (a.inj eq);omega
    have ey : A (Freight.square n t)≠y := fun eq => by
      have := square_sep _ t j v (by omega) (a.inj eq);omega
    simp [rename,exchange,ex,ey]
  have val := shuffle_equal a (regular_rename a ix iy) same h (miss n)
  rw [renamed] at val
  rw [Nat.two_mul]
  refine Eq.trans (congrArg (fun b => mix n (miss n) r A+b) val) ?_
  dsimp only
  rw [←add_mix]
  refine Eq.trans (mix_fixed h a _ 1 ?_) (Nat.mul_one _)
  intro X ok
  have flip := flips hn ok ix iy xy cx cy
  rw [miss_eq hn ok,miss_eq hn (regular_rename ok ix iy)]
  omega

def badCount (n r : Nat) (A : Board) :=
  if 3≤r then mass r/2 else mix n (miss n) r A

theorem badCount_eq (hn : 5≤n) (h : r≤n*n) (a : Regular n A) :
    badCount n r A=mix n (fun X => 1-accept n X) r A := by
  refine Eq.trans ?_ (mix_match h a (miss n) _ (fun _ t => miss_eq hn t))
  rw [badCount];split
  · rename_i lo
    exact Nat.div_eq_of_eq_mul_right (by decide) (half_free hn h lo a).symm
  rfl

#print axioms miss_eq
#print axioms half_free
#print axioms badCount_eq
end BoardSpread.Steer

