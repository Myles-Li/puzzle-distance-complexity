-- SPDX-License-Identifier: MIT
import TinyTable
/-!
检验下降区域是否遗漏盘面。一个精确的充要条件是初盘在表内，表内盘均可达，
且任何表内盘的下降后继仍在表内。这里给出其中用到的实盘运动引理。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1000000

inductive Dir where | up | dn | lt | rt
  deriving DecidableEq

def advance (z : XY) : Dir → XY
  | .up => (z.1-1,z.2)
  | .dn => (z.1+1,z.2)
  | .lt => (z.1,z.2-1)
  | .rt => (z.1,z.2+1)

theorem near (z : XY) (d : Dir) : Adj z (advance z d) := by
  cases d <;> simp [advance,Adj]

def shift (x : Normal 5) (d : Dir) := Belt.next x (advance x.2 d)

def Good (x : Normal 5) (d : Dir) :=
  RealEdge 5 x (shift x d) ∧ score 5 x=score 5 (shift x d)+1

inductive Path : Normal 5 → List Dir → Normal 5 → Prop
  | stay {x} : Path x [] x
  | head {x y d w} (good : Good x d) (tail : Path (shift x d) w y) : Path x (d::w) y

variable {x y z : Normal 5} {w : List Dir} {d : Dir} {g : Nat}

theorem directed (e : RealEdge 5 x y) : ∃ d, y=shift x d := by
  have a := e.2.2.1
  have take (d : Dir) (eq : y.2=advance x.2 d) : y=shift x d := by
    unfold shift
    rw [← eq]
    exact Prod.ext e.2.2.2.1 rfl
  unfold Adj at a
  rcases a with ⟨_,_ | _⟩|⟨_,_ | _⟩
  · exact ⟨.rt,take _ (by apply Prod.ext <;> simp only [advance] <;> omega)⟩
  · exact ⟨.lt,take _ (by apply Prod.ext <;> simp only [advance] <;> omega)⟩
  · exact ⟨.dn,take _ (by apply Prod.ext <;> simp only [advance] <;> omega)⟩
  · exact ⟨.up,take _ (by apply Prod.ext <;> simp only [advance] <;> omega)⟩

theorem unit_score (e : RealEdge 5 x y) :
    score 5 x=score 5 y+1 ∨ score 5 y=score 5 x+1 := by
  obtain ⟨ok,_,adj,move,i,hit⟩ := e
  have land : y.1 i=x.2 := by rw [move]; simp [scatter,hit]
  have same (j : Number 5) (diff : j≠i) :
      weight (rowGoal 5) x j=weight (rowGoal 5) y j := by
    have away : x.1 j≠y.2 := fun eq => diff (ok.unique _ _ (eq.trans hit.symm))
    unfold weight
    rw [move]
    simp [scatter,away]
  have balance := Belt.transfer (weight (rowGoal 5) x) (weight (rowGoal 5) y)
    (labels 5) (clean_labels 5) i (complete_labels 5 i) same
  have jump : weight (rowGoal 5) x i=weight (rowGoal 5) y i+1 ∨
      weight (rowGoal 5) y i=weight (rowGoal 5) x i+1 := by
    unfold weight md
    rw [hit,land]
    unfold Adj at adj
    omega
  unfold score manhattan
  omega

theorem Path.snoc (p : Path x w y) (gd : Good y d) :
    Path x (w++[d]) (shift y d) := by
  induction p with
  | stay => exact .head gd .stay
  | head h _ ih => exact .head h (ih gd)

theorem Path.price (p : Path x w y) :
    Walk (RealEdge 5) x w.length y ∧ w.length+score 5 y=score 5 x := by
  induction p with
  | stay => exact ⟨.root,Nat.zero_add _⟩
  | head h _ ih =>
    refine ⟨Walk.cons h.1 ih.1,?_⟩
    have := h.2
    rw [List.length_cons]
    omega

theorem Path.strict (p : Path S w y) :
    Strict (RealEdge 5) (score 5) 1 65 S w.length y := by
  refine strict_back p.price.1 (fun _ _ => score_step) ?_
  rw [Nat.one_mul,Nat.one_mul,p.price.2,cost]
  decide

theorem strict_direction (p : Strict (RealEdge 5) (score 5) 1 65 S g y) :
    g+score 5 y=63 ∧ ∃ w, Path S w y ∧ w.length=g := by
  induction p with
  | root => exact ⟨(Nat.zero_add _).trans cost,[],.stay,rfl⟩
  | @snoc k a b _ e cheap ih =>
    obtain ⟨old,w,walk,len⟩ := ih
    simp only [Nat.one_mul] at cheap
    have jump := unit_score e
    have fall : score 5 a=score 5 b+1 := by omega
    obtain ⟨d,rfl⟩ := directed e
    exact ⟨by omega,w++[d],walk.snoc ⟨e,fall⟩,by simp [len]⟩


end Geo.Tiny
