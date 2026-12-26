-- 给每条定向线固定两端的压平坐标，内部终点任意。单个名义终点只属于一个箱段。
import sparse.CrossRun
import sparse.MeshPost
namespace Rated.Mixed
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap w : Nat}
    {e : Leg} {g : Pattern R} {E : Nat → Leg} {f : Arc} {tick : Dest}


def Level (k : Nat) (e : Leg) :=
  (rim k e.first → e.input=0) ∧ (rim k e.last → e.output=0)

theorem initial_flat (w : Arc) (f : Pin R) (k : Nat) : Level k (w.initial f k) := by
  unfold Level Arc.initial
  split <;> constructor <;> intro u <;> exact if_pos u

theorem final_flat (w : Arc) (f : Pin R) (k : Nat) : Level k (w.final f k) := by
  unfold Level Arc.final
  split <;> constructor <;> intro u <;> exact if_pos u

def flat (h : 0<R) : Pattern R := ⟨fun _ => 0, fun _ => 0, fun _ => h, fun _ => h⟩

theorem orient_edge (lk : i<k) (l : Nat) (hi : rim k i) : rim k (oriented k l i) := by
  unfold rim at hi ⊢
  unfold oriented
  split <;>omega

theorem identify (u : FitsWidth k d R s) (db : d≤b) (o : e.on k R) :
    let l := e.number d s
    let i := oriented k l e.last
    Member ((flat u.2.1).grid u db) (e.stop k d s) (l,i) := by
  have lk := (Leg.data u o).1
  refine ⟨lk,?_⟩
  dsimp only
  rw [Pattern.line _ _ _ lk]
  refine ⟨orient_bound _ o.2.2.2.2.1,?_⟩
  rw [Leg.stop,Leg.endpt,beacon_code o.2.2.2.2.1 (u.place o.2.2.2.2.2.2)]
  exact beacon_ok (u.place o.2.2.2.2.2.2) _ _ _

theorem target_pos (u : FitsWidth k d R s) (db : d≤b) (o : e.on k R)
    (lk : l<4*k) (on : Region (strip u db (flat u.2.1) lk) i (e.stop k d s)) :
    e.number d s=l ∧ oriented k l e.last=i := by
  have e1 := identify u db o
  have e2 : Member ((flat u.2.1).grid u db) (e.stop k d s) (l,i) := by
    refine ⟨lk,?_⟩
    dsimp only
    rw [Pattern.line _ _ _ lk];exact on
  have same := one_line _ e1 e2
  subst l
  exact ⟨rfl,unique_region e1.2 e2.2⟩

theorem aligned_end (u : FitsWidth k d R s) (db : d≤b) (o : e.on k R)
    (z : Level k e) (lk : l<4*k) (on : Region (strip u db (flat u.2.1) lk) i (e.stop k d s))
    (edge : rim k i) : e.stop k d s=beacon k d l 0 i := by
  obtain ⟨num,id⟩ := target_pos u db o lk on
  have t := orient_edge on.1 l edge
  rw [←id,SharedGrid.reflect l o.2.2.2.2.1] at t
  rw [Leg.stop,Leg.endpt,beacon_code o.2.2.2.2.1 (u.place o.2.2.2.2.2.2),num,id,z.2 t,Nat.zero_mul]

theorem aligned_start (u : FitsWidth k d R s) (o : e.on k R) (z : Level k e)
    (lt : beacon k d l 0 0≤e.stop k d s) : beacon k d l 0 0≤e.start k d s := by
  have lead := code_bounds (e.number d s) (Leg.data u o).2.1
  have endS := code_bounds (e.number d s) (Leg.data u o).2.2
  have in0 := beacon_ok (u.place u.2.1) k l 0
  rw [Nat.zero_mul] at in0
  have large := Nat.lt_of_lt_of_le in0.2 (border_le k d l u.1)
  rw [border_end] at large
  have small := in0.1
  rw [border,Nat.zero_mul] at small
  by_cases low : e.number d s<l
  · have high : e.stop k d s ≤ l*(k*d) := Nat.le_trans endS.2 (Nat.mul_le_mul_right _ low)
    omega
  by_cases gt : l<e.number d s
  · have low : (l+1)*(k*d)<e.start k d s := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ gt) lead.1
    omega
  rw [Leg.start,Leg.inlet,beacon_code o.2.2.2.1 (u.place o.2.2.2.2.2.1),show e.number d s=l by omega]
  by_cases first : oriented k l e.first=0
  · have t := orient_edge u.1 l (show rim k 0 from Or.inl rfl)
    rw [←first,SharedGrid.reflect l o.2.2.2.1] at t
    rw [first,z.1 t,Nat.zero_mul];exact Nat.le_refl _
  exact Nat.le_trans (Nat.le_of_lt in0.2) (Nat.le_trans
    (border_le _ _ _ (show 1≤oriented k l e.first by omega))
    (beacon_ok (u.place o.2.2.2.2.2.1) _ _ _).1)

#print axioms aligned_end
#print axioms aligned_start
end Rated.Mixed

