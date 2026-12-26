-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterCross
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {u v r : Int} {i : Number n} {g : GroupD n} {f : Menu n}
variable {E W : List (Number n)}

theorem forward (row : 1≤r ∧ r+1≤n) (u : Int) (h : Nat)
    (ok : 1≤u ∧ u+h=v ∧ v≤n) (i : Number n) (f : Menu n) :
    Pass i f (r,u) (r+1,u) (r,v) (r+1,v)
      (4*h*bag f+h*f ((some i,false),true)) := by
  induction h generalizing u with
  | zero =>
    have eq : u=v := by omega
    subst u
    simpa using still i f (r,v) (r+1,v)
  | succ h ih =>
    have start := one row (u:=u) (v:=u+1) (by omega) (by omega) (.inl rfl) i f
    simp only [show decide (u<u+1)=true by simp;omega] at start
    have rest := ih (u+1) (by omega)
    apply (start.chain rest).mono
    rw [Nat.mul_succ,Nat.add_mul,Nat.succ_mul h]
    omega

theorem direct (row : 1≤r ∧ r+1≤n) (old : 1≤u ∧ u≤n) (new : 1≤v ∧ v≤n)
    (gap : u+(m:Int)=v ∨ (v+1=u ∧ m=1)) (i : Number n) (f : Menu n) :
    Pass i f (r,u) (n,n) (r,v) (n,n) (8*n*bag f + m*f ((some i,false),decide (u<v))) := by
  have p := (contact (c:=(r,u)) (b:=(r+1,u)) (by simp [InBoard];omega)
    (by simp [InBoard];omega) (by simp;omega) i f).1
  have z := (contact (c:=(r,v)) (b:=(r+1,v)) (by simp [InBoard];omega)
    (by simp [InBoard];omega) (by simp;omega) i f).2
  have core : Pass i f (r,u) (r+1,u) (r,v) (r+1,v)
      (4*m*bag f + m*f ((some i,false),decide (u<v))) := by
    rcases gap with fwd|⟨back,single⟩
    · have h := forward row u m (v:=v) (by omega) i f
      by_cases pos : u<v
      · simpa [pos] using h
      simpa [show m=0 by omega] using h
    subst m
    simpa using one row old new (.inr back) i f
  apply ((p.chain core).chain z).mono
  have bound : m≤n := by omega
  have le := Nat.mul_le_mul_right (bag f) (Nat.mul_le_mul_left 4 bound)
  rw [Nat.mul_assoc 4 m,Nat.mul_assoc 4 n] at le
  rw [Nat.mul_assoc 2 n,Nat.mul_assoc 4 m,Nat.mul_assoc 8 n]
  omega

theorem solo (x : Normal n) (i : Number n) : project [i] x=pose i (x.1 i) x.2 := by
  refine Prod.ext ?_ rfl
  funext j
  have eq : j.val=i := by simpa using j.property
  simp [pose,project,eq]

theorem short_path {u v : XY} (start : (board n k).1 i=u) (endp : home i=v)
    (path : Pass i g.price u (n,n) v (n,n) m) (pat : g.pattern=[i]) :
    lookup (board n k) g ≤ m := by
  obtain ⟨l,walk,le⟩ := path
  unfold lookup
  refine Nat.le_trans (minimum_le (n:=OptimalSearch.cost g.price l) ⟨l,?_,rfl⟩) le
  rw [pat,solo,solo,start]
  change Charged (ruleD n [i]) (pose i u (n,n)) l (pose i (home i) (n,n))
  rw [endp]
  exact walk

theorem right (ends : Ends k E) (fit : k<n) (pat : g.pattern=[i]) (mem : i∈E) :
    lookup (board n k) g≤8*n*bag g.price+(n-1)*g.price ((some i,false),true) := by
  obtain ⟨a,b,c,d⟩ := at_end ends mem
  have path := direct (r:=(home i).1) (u:=1) (v:=n) (m:=n-1)
    (by omega) (by omega) (by omega) (.inl (by omega)) i g.price
  rw [show decide ((1:Int)<n)=true by simp;omega] at path
  exact short_path d (show home i=((home i).1,(n:Int)) by rw [←c]) path pat

theorem left (ends : Ends k E) (fit : k<n) (pat : g.pattern=[i]) (mem : i∉E) :
    lookup (board n k) g≤8*n*bag g.price+1*g.price ((some i,false),false) := by
  rcases elsewhere ends mem with fixed|⟨a,b,c,d,e⟩
  · exact Nat.le_trans (short_path fixed rfl (still i _ _ _) pat) (Nat.zero_le _)
  have path := direct (r:=(home i).1) (u:=(home i).2+1) (v:=(home i).2) (m:=1)
    (by omega) (by omega) (by omega) (.inr ⟨rfl,rfl⟩) i g.price
  rw [show decide ((home i).2+1<(home i).2)=false by simp;omega] at path
  exact short_path e rfl path pat

#print axioms forward
#print axioms direct
#print axioms right
#print axioms left
end Geo.Roster
