/-
SPDX-License-Identifier: MIT
精确描述第一次降分时能出现的盘面。它们恰为从目标盘向上或向左连走三步的结果。
把盘面整体旋转半周，转为从左上角向右或向下的三步行程。
-/
import TinyFork
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def nearest (y : Normal n) :=
  Walk (RealEdge n) (tiny n) (2*D n+1) y ∧ score n y<score n (tiny n)

def shell (y : Normal n) :=
  Walk (RealEdge n) (flip (rowGoal n)) 3 (flip y) ∧ potential (flip y).2=5

theorem nearest_shell (big : 5≤n) (p : nearest y) : shell y := by
  have size : 3≤n := by omega
  obtain ⟨path,better⟩ := p
  obtain ⟨u,v,i,pre,eq,at4,quiet,e,off,hit,gain,tail⟩ := peak size path better
  obtain ⟨_,now,one,h⟩ := hit_profile size pre eq at4 quiet e off hit gain
  rw [show D n=(D n-1)+1 by unfold D;omega] at tail
  obtain ⟨z,step,down,rest⟩ := peel tail
  obtain ⟨j,t⟩ := (goal_full (show 0<n by omega)).2 (1,2)
    (by simp [InBoard];omega) (by simp [rowGoal];omega)
  have corner : z.2=(1,1) := (force (i:=j) step down one (t.trans now.symm)).symm.trans (h j t)
  have small := lower size path better
  have init := four size
  have valid := EHC.solves_next (solved size) path
  obtain ⟨k,c,r,q⟩ := EHC.solve true big valid
  obtain ⟨a,_,count,_⟩ := q.result big valid
  have length := (after_first big valid (by omega) (improvement size path better) q).1
  rw [zero_score] at count
  have three : k=3 := by omega
  rw [three] at a
  have near := potential_walk (reverse_path a)
  have close := potential_walk (reverse_path rest.path.1)
  have bounds := valid.1.1.blank
  refine ⟨flip_walk (reverse_path a),?_⟩
  rw [corner] at close
  simp only [D,potential,rowGoal,InBoard,flip_blank,mirror] at close near bounds ⊢
  omega

theorem inside_three (big : 5≤n) (start : x.2=(1,1))
    (path : Walk (RealEdge n) x k y) (short : k≤3) :
    Along n (Mark.patch (focus n)) x k y ∧ potential y.2≤2+k := by
  induction path with
  | root =>
    rw [start] <;> try simp [potential]
    apply Along.start
    rw [start]; simp [Mark.patch,focus]; omega
  | @snoc k u v _ e ih =>
    obtain ⟨route,bound⟩ := ih (by omega)
    have small := potential_step (edge_rev e)
    refine ⟨.step route e ?_,by omega⟩
    have spot := e.2.1
    simp only [Mark.patch,focus,potential,InBoard] at spot small bound ⊢
    omega

theorem in_rectangle (bound : Mark.patch (focus n) a)
    (eq : md a b+md b (focus n)=md a (focus n)) : Mark.patch (focus n) b := by
  simp only [Mark.patch,md,focus] at eq bound ⊢
  omega

theorem three_gap (bound : Mark.patch (focus n) a)
    (spot : InBoard n a) (level : potential a=5) : md a (focus n)+3=D n := by
  simp only [md,potential,Mark.patch,InBoard,focus,D] at level spot bound ⊢
  omega

theorem shell_nearest (big : 5≤n) (p : shell y) : nearest y := by
  have size : 3≤n := by omega
  obtain ⟨w,level⟩ := p
  have origin := goal_full (show 0<n by omega)
  have full := flip_full origin
  have start : (flip (rowGoal n)).2=(1,1) := at_corner rfl
  have ok := walk_full full w
  have approach := (inside_three big start w (Nat.le_refl _)).1
  have bound := approach.last
  have spot := ok.1.blank
  obtain ⟨h,fh,_⟩ := ready size
  obtain ⟨z,center,endPath⟩ := travel ok h (fun _ => in_rectangle bound)
  have cost := three_gap bound spot level
  have good := walk_full ok endPath.path
  have turn4 := square good (focus n) center fh
  have route := (approach.join endPath).returning (walk_full good turn4)
    (inject _) (fun _ h => Mark.fixed h)
  have plan := flip_walk ((endPath.path.join turn4).join route)
  rw [twice_flip,show md (flip y).2 (focus n)+4+(3+md (flip y).2 (focus n))=2*D n+1
    by omega] at plan
  have back := flip_walk w
  rw [twice_flip,twice_flip] at back
  refine ⟨reverse_path plan,?_⟩
  have low := score_le (reverse_path back)
  rw [four size]
  omega

theorem nearest_iff (big : 5≤n) : nearest y ↔ shell y :=
  ⟨nearest_shell big,shell_nearest big⟩

#print axioms nearest_iff
end Geo.Basin.Tiny
