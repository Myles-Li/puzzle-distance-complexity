/-
SPDX-License-Identifier: MIT
任何指定的严格下降路径都能作为贪心最佳优先的初始展开次序。
达到高度阈值前，当前低于阈值的整个连通分量都必须已经展开。
-/
import BasinFront
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Front
set_option maxHeartbeats 1150000
variable {n k R b m : Nat} {s x y z : Normal n} {C D E : List (Normal n)}

structure Direct (s x : Normal n) (C : List (Normal n)) : Prop where
  log : Run s [] C
  origin : s∈C
  last : x∈C
  earlier : ∀ y, y∈C → ∃ j, Falls n y j x

theorem Direct.more (a : Direct s x C) (large : 1<score n x) : ¬Done s C := by
  intro final
  rcases final.2 with same|⟨z,mem,near⟩
  · exact final.1 (same.symm ▸ a.origin)
  obtain ⟨j,d⟩ := a.earlier _ mem
  have eq := d.path.2
  have one := score_step near
  rw [zero_score] at one
  omega

theorem Direct.extend (a : Direct s x C) (e : RealEdge n x y)
    (cheaper : score n x=score n y+1) (pos : 0<score n y) : Direct s y (y::C) := by
  have fresh : y∉C := by
    intro mem
    obtain ⟨j,d⟩ := a.earlier _ mem
    have := d.path.2
    omega
  have pick : MinKey s C y := by
    refine ⟨⟨fresh,.inr ⟨x,a.last,e⟩⟩,?_⟩
    intro v pending
    rcases pending.2 with same|⟨z,mem,near⟩
    · exact False.elim (pending.1 (same.symm ▸ a.origin))
    obtain ⟨j,d⟩ := a.earlier _ mem
    have := d.path.2
    have := score_step near
    omega
  refine ⟨a.log.push (a.more (by omega)) pick,List.mem_cons.mpr (.inr a.origin),
    List.mem_cons_self _ _,?_⟩
  intro z mem
  rcases List.mem_cons.mp mem with rfl|m
  · exact ⟨0,.start⟩
  obtain ⟨j,d⟩ := a.earlier _ m
  exact ⟨j+1,.move d e cheaper⟩

theorem falling (f : Falls n s k x) (positive : 0<score n x) :
    ∃ C, Direct s x C ∧ C.length=k+1 := by
  induction f with
  | start =>
    have ne : s≠rowGoal n := by intro e; rw [e,zero_score] at positive; omega
    have enter (v) (p : Pending s [] v) : v=s := p.2.resolve_right (by simp)
    have first : MinKey s [] s := ⟨⟨by simp,.inl rfl⟩,fun v p => by rw [enter _ p]; exact Nat.le_refl _⟩
    have initial : Run s [] [s] := .push .stay (fun h => ne (enter _ h).symm) first
    exact ⟨[s],⟨initial,by simp,by simp,fun v m => by
      simp at m
      subst v
      exact ⟨0,.start⟩⟩,rfl⟩
  | move _ e cheap ih =>
    obtain ⟨C,a,len⟩ := ih (by omega)
    exact ⟨_,a.extend e cheap positive,by simp [len]⟩

def AllLow (s x : Normal n) (b R : Nat) (C : List (Normal n)) :=
  ∀ y, Pending s C y → score n y<score n x+b → Inside n R x y

theorem direct_low (a : Direct s x C) (room : b<R) : AllLow s x b R C := by
  intro y pending low
  rcases pending.2 with same|⟨v,m,near⟩
  · exact False.elim (pending.1 (same.symm ▸ a.origin))
  obtain ⟨j,d⟩ := a.earlier v m
  obtain ⟨path,cost⟩ := d.path
  have := score_step near
  have high : score n x+j<score n x+R := by omega
  exact ⟨_,(low_path (reverse_path path) high).step near (by omega)⟩


theorem AllLow.next (safe : AllLow s x b R C) (room : b≤R)
    (chosen : Pending s C z) (cheap : score n z<score n x+b) :
    AllLow s x b R (z::C) := by
  have access := safe _ chosen cheap
  intro y pending low
  have fresh : y∉C := fun m => pending.1 (List.mem_cons.mpr (.inr m))
  rcases pending.2 with same|⟨v,m,e⟩
  · exact safe _ ⟨fresh,.inl same⟩ low
  rcases List.mem_cons.mp m with hit|earlier
  · subst v
    obtain ⟨k,p⟩ := access
    exact ⟨k+1,p.step e (by omega)⟩
  exact safe _ ⟨fresh,.inr ⟨v,earlier,e⟩⟩ low

theorem covers (base : x=s ∨ x∈C) (pick : MinKey s C z) (high : score n x+b≤score n z)
    (inReach : Inside n b x y) : y∈C := by
  obtain ⟨k,p⟩ := inReach
  induction p with
  | start low =>
    by_cases m : x∈C
    · exact m
    have := pick.2 _ ⟨m,.inl (base.resolve_right m)⟩
    omega
  | @step _ u v _ edge low ih =>
    by_cases m : v∈C
    · exact m
    have := pick.2 _ ⟨m,.inr ⟨u,ih,edge⟩⟩
    omega

def Crossed (s x : Normal n) (b R : Nat) (C D : List (Normal n)) :=
  ∃ E z, Run s C E ∧ ¬Done s E ∧ MinKey s E z ∧ Run s (z::E) D ∧
   score n x+b≤score n z ∧
   (∀ y, y∈E → y∉C → score n y<score n x+b ∧ Inside n R x y) ∧
   (∀ y, Inside n b x y → y∈E)

theorem either_side (base : x=s ∨ x∈C) (room : b≤R) (safe : AllLow s x b R C)
    (p : Run s C D) :
    Crossed s x b R C D ∨
    AllLow s x b R D ∧ (∀ y, y∈D → y∉C → score n y<score n x+b ∧ Inside n R x y) := by
  induction p with
  | stay => exact .inr ⟨safe,fun _ m avoid => False.elim (avoid m)⟩
  | @push D y p further pick ih =>
    rcases ih with ⟨E,z,a,more,sel,path,high,added,cover⟩|⟨prev,added⟩
    · exact .inl ⟨E,z,a,more,sel,path.push further pick,high,added,cover⟩
    by_cases high : score n x+b≤score n y
    · have base' : x=s ∨ x∈D := base.imp_right (fun m => p.includes m)
      exact .inl ⟨D,y,p,further,pick,.stay,high,added,fun _ m => covers base' pick high m⟩
    have cheap := Nat.lt_of_not_le high
    refine .inr ⟨prev.next room pick.1 cheap,?_⟩
    intro v mem off
    rcases List.mem_cons.mp mem with same|before
    · subst v
      exact ⟨cheap,prev _ pick.1 cheap⟩
    exact added _ before off

theorem crosses (base : x=s ∨ x∈C) (space : 0<b) (room : b≤R) (safe : AllLow s x b R C)
    (out : ¬Inside n R x (rowGoal n)) (p : Run s C D) (done : Done s D) :
    Crossed s x b R C D := by
  rcases either_side base room safe p with yes|⟨all,_⟩
  · exact yes
  exact False.elim (out (all _ done (by rw [zero_score]; omega)))

#print axioms crosses
#print axioms falling
end Geo.Basin.Front
