-- 物理上先后两臂在演练中都从拐角向端点。第一臂按事件反序，第二臂按正序。
import sparse.CrossPin
namespace Rated.Mixed
open SlideCore SharedGrid SharedLine.Spot TimedDrain
open SharedLine (total total_mono total_change total_const)
variable {k b n N D R s h J H P i j l t r x y a c d : Nat} {p f : Plane k b}
  {z : SlotPlan k b N} {u v : Bool} {X Y : Dest} {m : Map}

variable {w : Arc}

def Arc.initial (z : Arc) (f : Pin R) (k : Nat) : Leg :=
  if z.role=0 then
    ⟨z.src.1,z.role,squash k z.src.1 f.atPoint.1,z.dst.2,z.src.2,
      squash k z.dst.2 f.atPoint.2,squash k z.src.2 z.incoming⟩
  else
    ⟨z.src.2,z.role,squash k z.src.2 f.atPoint.2,z.dst.1,z.src.1,
      squash k z.dst.1 f.atPoint.1,squash k z.src.1 z.incoming⟩
def Arc.final (z : Arc) (f : Pin R) (k : Nat) : Leg :=
  if z.role=0 then
    ⟨z.dst.2,z.role,squash k z.dst.2 f.atPoint.2,z.src.1,z.dst.1,
      squash k z.src.1 f.atPoint.1,squash k z.dst.1 z.outgoing⟩
  else
    ⟨z.dst.1,z.role,squash k z.dst.1 f.atPoint.1,z.src.2,z.dst.2,
      squash k z.src.2 f.atPoint.2,squash k z.dst.2 z.outgoing⟩

theorem Arc.initial_ok (e : w.valid k R) (f : Pin R) : (w.initial f k).on k R := by
  obtain ⟨x,y,r,a,_⟩ := e
  unfold initial
  split
  · exact ⟨x.1,r,squash_lt _ _ f.good.1,y.2,x.2,squash_lt _ _ f.good.2,squash_lt _ _ a⟩
  exact ⟨x.2,r,squash_lt _ _ f.good.2,y.1,x.1,squash_lt _ _ f.good.1,squash_lt _ _ a⟩

theorem Arc.final_ok (e : w.valid k R) (f : Pin R) : (w.final f k).on k R := by
  obtain ⟨x,y,r,_,c⟩ := e
  unfold final
  split
  · exact ⟨y.2,r,squash_lt _ _ f.good.2,x.1,y.1,squash_lt _ _ f.good.1,squash_lt _ _ c⟩
  exact ⟨y.1,r,squash_lt _ _ f.good.1,x.2,y.2,squash_lt _ _ f.good.2,squash_lt _ _ c⟩

theorem Arc.close (e : w.valid k R) (f : Pin R) (q : Mesh k b R s) :
    (w.final f k).stop k (b-4) s - (w.final f k).start k (b-4) s + 1 +
      ((w.initial f k).stop k (b-4) s - (w.initial f k).start k (b-4) s) ≤
      dist (w.U f k b s) (w.T f k b s) + 1 := by
  have x := (Leg.cross (b:=b) q.narrow (initial_ok e f)).resolve_right (by omega)
  have y := (Leg.cross (b:=b) q.narrow (final_ok e f)).resolve_right (by omega)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right y 1) x) ?_
  by_cases eq : w.role=0 <;>
    simp only [U,T,base,stamp,cornerAt,dist,norm,Leg.inlet,Leg.endpt,initial,final,left,right,eq,if_true,if_false]
    <;>omega

theorem initial_side (e : w.valid k R) (f : Pin R) (d s : Nat) :
    horizontal true ((w.initial f k).number d s) = decide (w.role=0) := by
  have t := ((w.initial f k).ident (Arc.initial_ok e f).2.1 d s).2.1
  unfold horizontal
  by_cases eq : w.role=0
  · simp only [Arc.initial,if_pos eq,eq,if_true] at t
    rw [if_pos (by simp only [Arc.initial,if_pos eq,eq,if_true];omega),eq];rfl
  have g := e.2.2.1
  simp only [Arc.initial,if_neg eq] at t
  simp only [Arc.initial,if_neg eq,decide_eq_false eq]
  rw [if_neg (by omega)];rfl

theorem final_side (e : w.valid k R) (f : Pin R) (d s : Nat) :
    horizontal false ((w.final f k).number d s) = decide (w.role≠0) := by
  have t := ((w.final f k).ident (Arc.final_ok e f).2.1 d s).2.1
  unfold horizontal
  by_cases eq : w.role=0
  · simp only [Arc.final,if_pos eq,eq,if_true] at t
    rw [if_pos (by simp only [Arc.final,if_pos eq,eq,if_true];omega),eq];rfl
  have g := e.2.2.1
  simp only [Arc.final,if_neg eq] at t
  simp only [Arc.final,if_neg eq,decide_eq_true eq]
  rw [if_neg (by omega)];rfl

#print axioms Arc.close
end Rated.Mixed

