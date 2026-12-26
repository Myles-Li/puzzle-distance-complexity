/-
SPDX-License-Identifier: MIT
显式保存最短解沿途的有序盘面列表。单调接近路径可由终盘读出，
首次降分后的每一步又受目标标签唯一确定。
-/
import TinyRange
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {u v w : Normal n} {L M : List (Normal n)}

inductive Trail (n : Nat) : Normal n → List (Normal n) → Normal n → Prop where
  | stop {x} : Trail n x [] x
  | push {x y z L} (e : RealEdge n x y) (p : Trail n y L z) : Trail n x (y::L) z

theorem Trail.walk (p : Trail n x L y) : Walk (RealEdge n) x L.length y := by
  induction p with
  | stop => exact .root
  | push e _ ih => exact Walk.cons e ih

theorem Trail.join (p : Trail n x L y) (q : Trail n y M z) :
    Trail n x (L++M) z := by
  induction p with
  | stop => exact q
  | push e _ ih => exact .push e (ih q)

theorem record (p : Walk (RealEdge n) x k y) :
    ∃ L, Trail n x L y ∧ L.length=k := by
  induction p with
  | root => exact ⟨[],.stop,rfl⟩
  | @snoc k u y _ e ih =>
    obtain ⟨L,pre,len⟩ := ih
    exact ⟨L++[y],pre.join (.push e .stop),by simp [len]⟩

theorem Trail.cut (p : Trail n x L y) (k : Nat) (long : k≤L.length) :
    ∃ a b u, Trail n x a u ∧ Trail n u b y ∧ a.length=k ∧ a++b=L := by
  induction p generalizing k with
  | stop =>
    have eq : k=0 := by simpa using long
    exact ⟨[],[],_,.stop,.stop,eq.symm,rfl⟩
  | @push x y z l e p ih =>
    cases k with
    | zero => exact ⟨[],_,_,.stop,.push e p,rfl,rfl⟩
    | succ k =>
      obtain ⟨a,b,u,pre,post,len,same⟩ := ih k (by simpa using long)
      exact ⟨y::a,b,u,.push e pre,post,by simp [len],by simp [same]⟩

theorem Trail.fixed (p : Trail n x L y) (q : Trail n x L z) : y=z := by
  induction p with
  | stop => cases q;rfl
  | push _ _ ih =>
    cases q with
    | push _ t => exact ih t

theorem ray_unique (p : Trail n x L y) (q : Trail n x M y) (spot : Quad y.2)
    (cost : level x.2=level y.2+(L.length:Int)) (same : L.length=M.length) :
    L=M := by
  induction p generalizing M with
  | stop => cases q <;> simp_all
  | @push x u y L e p ih =>
    cases q with
    | stop => simp at same
    | @push _ v _ M f q =>
      simp only [List.length_cons] at same cost
      have a := level_upper (reverse_path p.walk)
      have b := level_upper (reverse_path q.walk)
      have e1 := level_upper (reverse_path (Walk.snoc Walk.root e))
      have e2 := level_upper (reverse_path (Walk.snoc Walk.root f))
      have du : level x.2=level u.2+1 := by omega
      have dv : level x.2=level v.2+1 := by omega
      have ru : Ray false u y := ⟨spot,by simp,_,p.walk,by omega⟩
      have rv : Ray false v y := ⟨spot,by simp,_,q.walk,by omega⟩
      have blank := ru.branch rv e f du dv
      have eq := (landed e blank).trans (landed f rfl).symm
      subst v
      rw [ih q spot (by omega) (by omega)]

theorem light_unique (p : Trail n x L (rowGoal n)) (q : Trail n x M (rowGoal n))
    (u : light x) (len : L.length=score n x) (same : M.length=L.length) : L=M := by
  induction L generalizing x M with
  | nil => cases M <;> simp at same ⊢
  | cons z L ih =>
    cases p with
    | push e p =>
      cases q with
      | stop => simp at same
      | @push _ w _ M f q =>
        have a := score_le p.walk
        have b := score_le q.walk
        have d := delta f
        simp only [List.length_cons] at len same
        obtain ⟨i,hit⟩ := e.2.2.2.2
        obtain ⟨land,_,bill⟩ := slide e hit
        have := u i
        have home : (rowGoal n).1 i=x.2 := by
          have t : z.1 i=(rowGoal n).1 i := Classical.byContradiction fun h => by
            have := wrong h
            omega
          exact t.symm.trans land
        have now := force f (by omega) u home
        have eq := (landed e (hit.symm.trans now)).trans (landed f rfl).symm
        subst w
        rw [ih p q (lighter e (by omega) u) (by omega) (by omega)]

theorem tail_unique (big : 3≤n) (w : Walk (RealEdge n) (tiny n) (D n) x)
    (p : Trail n x L (rowGoal n)) (q : Trail n x M (rowGoal n))
    (len : L.length=D n+4) (same : M.length=D n+4) : L=M := by
  cases p with
  | stop => simp at len
  | @push _ u _ L e p =>
    cases q with
    | stop => simp at same
    | @push _ v _ M f q =>
      simp only [List.length_cons] at len same
      have pw := p.walk
      have qw := q.walk
      rw [show L.length=D n+3 by omega] at pw
      rw [show M.length=D n+3 by omega] at qw
      obtain ⟨_,atU,one,_,_,price⟩ := launch big w e pw
      have atV := (launch big w f qw).2.1
      have eq := (landed e atU).trans (landed f atV).symm
      subst v
      rw [light_unique p q one (by omega) (by omega)]

#print axioms ray_unique
#print axioms tail_unique
end Geo.Basin.Tiny
