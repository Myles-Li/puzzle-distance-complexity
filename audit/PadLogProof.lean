-- SPDX-License-Identifier: MIT
-- 所有棋路的违例账本。列表外的牌在整段中只能沿最短路径移动。
import PadLog
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
open ClearRows Parking OptimalSearch Belt.Reversed
namespace MDPad
variable {n k u v : Nat} {X Y Z : Normal n} {i j : Number n} {l : List (Number n)}

theorem log_swap (e : RealEdge n Y Z) (hit : Y.1 i=Z.2) : Z.1 i=Y.2 := by
  rw [e.2.2.2.1,scatter,if_pos hit]

theorem log_still (e : RealEdge n Y Z) (hit : Y.1 i=Z.2) (ne : j≠i) : Z.1 j=Y.1 j := by
  have diff : Y.1 j≠Z.2 := fun eq => ne (e.1.unique j i (eq.trans hit.symm))
  rw [e.2.2.2.1,scatter,if_neg diff]

theorem log_shift (e : RealEdge n Y Z) (hit : Y.1 i=Z.2) (x : Pos) :
    Geo.md x (Y.1 i)+1=Geo.md x (Z.1 i) ∨ Geo.md x (Z.1 i)+1=Geo.md x (Y.1 i) := by
  have adj := e.2.2.1
  rw [log_swap e hit,hit]
  unfold Adj at adj
  unfold Geo.md
  omega

theorem log_transfer (e : RealEdge n Y Z) (hit : Y.1 i=Z.2) :
    Geo.score n Y+Geo.weight (rowGoal n) Z i=Geo.score n Z+Geo.weight (rowGoal n) Y i := by
  apply Belt.transfer _ _ _ (Geo.clean_labels n) i (Geo.complete_labels n i)
  intro j ne; rw [Geo.weight,Geo.weight,log_still e hit ne]

theorem record_walk (p : Walk (RealEdge n) X k Y) : ∃ l, Log X k Y l := by
  induction p with
  | root => exact ⟨[],.root⟩
  | snoc _ e ih =>
    obtain ⟨l,h⟩ := ih
    obtain ⟨i,hit⟩ := e.2.2.2.2
    rcases log_shift e hit (cell n i) with up|down
    · exact ⟨_,.bad h e hit up⟩
    exact ⟨_,.good h e hit down⟩

theorem Log.walk (p : Log X k Y l) : Walk (RealEdge n) X k Y := by
  induction p with
  | root => exact .root
  | good _ e _ _ ih => exact .snoc ih e
  | bad _ e _ _ ih => exact .snoc ih e

theorem Log.balance (p : Log X k Y l) :
    k+Geo.score n Y=Geo.score n X+2*l.length := by
  induction p with
  | root => simp
  | good _ e hit _ ih => have := log_transfer e hit; omega
  | bad _ e hit _ ih => have := log_transfer e hit; rw [List.length_cons]; omega

theorem Log.finish (p : Log X k (rowGoal n) l) : k=Geo.score n X+2*l.length := by
  have h := p.balance
  rwa [Geo.zero_score,Nat.add_zero] at h

theorem Log.bound (p : Log X k Y l) (i : Number n) :
    Geo.weight (rowGoal n) Y i≤Geo.weight (rowGoal n) X i+l.length := by
  induction p with
  | root => simp
  | @good _ _ Z _ j _ e hit down ih =>
    by_cases same : i=j
    · subst i; omega
    rw [Geo.weight,log_still e hit same]
    exact ih
  | @bad _ _ _ _ j _ e hit up ih =>
    rw [List.length_cons]
    by_cases same : i=j
    · subst i; omega
    rw [Geo.weight,log_still e hit same]
    exact Nat.le_trans ih (Nat.le_succ _)

end MDPad

open ClearRows Parking OptimalSearch Belt.Reversed
namespace MDPad
variable {n k u v : Nat} {X Y Z : Normal n} {i j : Number n} {l : List (Number n)}

theorem log_triangle (a b c : Pos) : Geo.md a c≤Geo.md a b+Geo.md c b := by
  have coord (x y z : Int) : (x-z).natAbs≤(x-y).natAbs+(z-y).natAbs := by omega
  have x := coord a.1 b.1 c.1
  have y := coord a.2 b.2 c.2
  unfold Geo.md; omega

theorem Log.rect (p : Log X k Y l) (i : Number n) (off : i∉l) :
    Geo.md (X.1 i) (Y.1 i)+Geo.weight (rowGoal n) Y i=Geo.weight (rowGoal n) X i := by
  induction p with
  | root => simp [Geo.md]
  | @good _ _ Z _ j _ e hit down ih =>
    have prev := ih off
    by_cases same : i=j
    · subst j
      have move := log_shift e hit (X.1 i)
      have tri := log_triangle (X.1 i) (Z.1 i) ((rowGoal n).1 i)
      have swap : Geo.md (X.1 i) ((rowGoal n).1 i)=Geo.weight (rowGoal n) X i := by
        unfold Geo.weight Geo.md
        omega
      rw [swap] at tri
      change _≤_+Geo.weight (rowGoal n) Z i at tri
      omega
    rw [Geo.weight,log_still e hit same]
    exact prev
  | @bad _ _ _ _ j _ e hit _ ih =>
    rw [List.mem_cons,not_or] at off
    rw [Geo.weight,log_still e hit off.1]
    exact ih off.2

theorem Log.cut (p : Log X k Y l) (eq : k=u+v) :
    ∃ Z l1 l2, Log X u Z l1 ∧ Log Z v Y l2 ∧ l=l2++l1 := by
  induction p generalizing v with
  | root =>
    have hu : u=0 := by omega
    have hv : v=0 := by omega
    subst u; subst v
    exact ⟨_,[],[],.root,.root,rfl⟩
  | good prev edge hit down ih =>
    cases v with
    | zero =>
      rw [Nat.add_zero u] at eq
      subst u
      exact ⟨_,_,[],.good prev edge hit down,.root,rfl⟩
    | succ v =>
      obtain ⟨Z,a,b,h,g,e⟩ := ih (v:=v) (by omega)
      exact ⟨Z,a,b,h,.good g edge hit down,e⟩
  | bad prev edge hit up ih =>
    cases v with
    | zero =>
      rw [Nat.add_zero u] at eq
      subst u
      exact ⟨_,_,[],.bad prev edge hit up,.root,rfl⟩
    | succ v =>
      obtain ⟨Z,a,b,h,g,e⟩ := ih (v:=v) (by omega)
      exact ⟨Z,a,_,h,.bad g edge hit up,by rw [List.cons_append,e]⟩

end MDPad
#print axioms MDPad.record_walk
#print axioms MDPad.Log.balance
#print axioms MDPad.Log.bound
#print axioms MDPad.Log.rect
#print axioms MDPad.Log.cut
