-- SPDX-License-Identifier: MIT
-- 将粗格的单位边连通性提升至放大后各管的大格连通性。
import Corridors

namespace Upper.Forge
open TileCharge Lattice Coarse
open Grid (Kit Post)
open Physical (coord along across)

def Flood (s P : Set) :=
  ∀ p, s p → P p → ∀ d, s (step p d) → P (step p d)

def stepAlong (i up : Bool) : Pipe.Side :=
  if i then (if up then .south else .north) else (if up then .east else .west)

theorem step_line (i : Bool) (x y : Int) (up : Bool) :
    step (coord i x y) (stepAlong i up) = coord i (if up then x+4 else x-4) y := by
  cases i <;> cases up <;> rfl

variable {r : Kit} {n j : Nat} {b i : Bool} {e f : Segment} {x z p : Cell} {P : Set} {u : Post}

theorem run_shift (x : Int) (up : Bool) (r : Kit) (e : Segment) :
    step (atLine r e x) (stepAlong e.axis up) =
      atLine r e (if up then x+4 else x-4) :=
  step_line _ _ _ _

theorem closed_line (he : Enables r j b e)
    (cl : Flood (Field r j b) P) {a t : Int}
    (left : Run r j b e (atLine r e a)) (right : Run r j b e (atLine r e t))
    (seed : P (atLine r e a)) : P (atLine r e t) := by
  rw [run_iff] at left right
  suffices visit : ∀ k : Nat, ∀ v : Int, (v-t).natAbs ≤ k → t ≤ rear r j b e →
      v % 4 = 0 → front r j b e ≤ v → v ≤ rear r j b e →
      P (atLine r e v) → P (atLine r e t) from
    visit (a-t).natAbs a (Nat.le_refl _) right.2.2.2 left.1 left.2.2.1 left.2.2.2 seed
  intro k
  induction k with
  | zero =>
    intro v h _ _ _ _ pv
    have eq : v = t := by omega
    rwa [← eq]
  | succ k ih =>
    intro v dist hi mod lo bound hold
    have here : Field r j b (atLine r e v) :=
      ⟨_,he,(run_iff _ _ _ _ _).mpr ⟨mod,left.2.1,lo,bound⟩⟩
    by_cases same : v = t
    · rwa [← same]
    by_cases advance : v < t
    · have there : Field r j b (atLine r e (v+4)) :=
        ⟨_,he,(run_iff _ _ _ _ _).mpr ⟨by omega,left.2.1,by omega,by omega⟩⟩
      have pick := cl _ here hold (stepAlong e.axis true)
      rw [run_shift,if_pos rfl] at pick
      exact ih (v+4) (by omega) hi (by omega) (by omega) (by omega) (pick there)
    · have there : Field r j b (atLine r e (v-4)) :=
        ⟨_,he,(run_iff _ _ _ _ _).mpr ⟨by omega,left.2.1,by omega,by omega⟩⟩
      have pick := cl _ here hold (stepAlong e.axis false)
      simp only [run_shift,Bool.false_eq_true,if_false] at pick
      exact ih (v-4) (by omega) hi (by omega) (by omega) (by omega) (pick there)

def Full (r : Kit) (j : Nat) (b : Bool) (P : Set) (e : Segment) :=
  ∀ x, Run r j b e x → P x

theorem fill_run (he : Enables r j b e) (cl : Flood (Field r j b) P)
    (contains : Run r j b e x) (seed : P x) : Full r j b P e := by
  intro y hy
  have point {z : Cell} (hz : Run r j b e z) : atLine r e (along e.axis z) = z := by
    rw [atLine,← hz.2.1,reconstruct]
  have hx := point contains
  have wy := point hy
  rw [← wy]
  exact closed_line he cl (by rwa [hx]) (by rwa [wy]) (by rwa [hx])

theorem Segment.order (e : Segment) : e.low.1+e.low.2 < e.high.1+e.high.2 := by
  rcases e with ⟨p,i⟩
  cases i <;> simp [Segment.high,Grid.ahead,eastOf,southOf] <;> omega

theorem segment_color (h : Spec r n) (post : r.post j = some u)
    (wire : e.Used r j) (notCut : e ≠ Segment.selected u) (atP : e.At p) :
    u.cut.side e.low = u.cut.side p := by
  rcases atP with rfl | rfl
  · rfl
  obtain ⟨_,g,_⟩ := h.marks _ _ post
  rcases g.same _ _ wire with yes | ⟨l,z⟩ | ⟨l,z⟩
  · exact yes
  · exact False.elim (notCut (Segment.same l z))
  · have a := e.order
    have b := Grid.divider_order u
    rw [l,z] at a
    omega

def Paint (r : Kit) (j : Nat) (b : Bool) (p : Cell) :=
  ∀ u, r.post j = some u → u.cut.side p = b

theorem ends_same (h : Spec r n) (used : e.Used r j) (face : e.At p) (ok : Paint r j b p) :
    Enables r j b e := by
  refine ⟨used,?_⟩
  cases z : r.post j with
  | none => trivial
  | some u =>
    by_cases eq : e = Segment.selected u
    · exact Or.inl eq
    · exact Or.inr ((segment_color h z used eq face).trans (ok _ z))

theorem at_vertex (h : Spec r n) (face : e.At p)
    (plain : Through r.drawing p) (paint : Paint r j b p) :
    Run r j b e (r.size.spot p) := by
  have l : along e.axis (r.size.spot p) = r.size.row (along e.axis p) := by
    cases e.axis <;> rfl
  have y : across e.axis (r.size.spot p) = r.size.row (across e.axis p) := by
    cases e.axis <;> rfl
  have cut (on : selected (r.post j) e = true) : ∃ u, r.post j = some u ∧ e = Segment.selected u := by
    cases z : r.post j with
    | none => simp [selected,z] at on
    | some u => exact ⟨u,rfl,by simpa [selected,z] using on⟩
  obtain ⟨outside,away,no⟩ := plain
  obtain ⟨_,_,le,_⟩ := span h j b e
  rw [Run,aligned_dir e.axis,l,y]
  refine ⟨⟨row_grid h _,row_grid h _⟩,?_,?_⟩
  · rcases face with rfl|rfl
    · rfl
    · rw [e.step_along.2]; rfl
  rcases face with rfl|rfl
  · have first : (selected (r.post j) e && b) = false := by
      cases zs : selected (r.post j) e with
      | false => rfl
      | true =>
        obtain ⟨u,hp,rfl⟩ := cut zs
        have eq := (h.marks _ _ hp).2.1.left.symm.trans (paint _ hp)
        rw [← eq]; rfl
    have eq : front r j b e = r.size.row (along e.axis e.low) := by
      simp [front,first,outside,away,trim_zero no,baseX]
    omega
  · have last : (selected (r.post j) e && !b) = false := by
      cases zs : selected (r.post j) e with
      | false => rfl
      | true =>
        obtain ⟨u,hp,rfl⟩ := cut zs
        have eq := (h.marks _ _ hp).2.1.right.symm.trans (paint _ hp)
        rw [← eq]; rfl
    have eq : rear r j b e = r.size.row (along e.axis e.high) := by
      simp [rear,last,trim_zero no,baseX,e.step_along.1,Grid.Scale.row_next]
    omega

theorem coarse (h : Spec r n) (cl : Flood (Field r j b) P)
    (cut : ∀ u, r.post j = some u → Full r j b P (Segment.selected u)) :
    Connected r j (fun e => remainder (r.post j) b e → Full r j b P e) := by
  intro left used lit right wire link onRight
  obtain ⟨p,atL,atR,through⟩ := link
  by_cases direct : ∃ u, r.post j = some u ∧ right = Segment.selected u
  · obtain ⟨u,hp,eq⟩ := direct
    rw [eq]
    exact cut u hp
  have color : Paint r j b p := by
    intro u hp
    have different : right ≠ Segment.selected u := fun e => direct ⟨u,hp,e⟩
    rw [hp,remainder] at onRight
    exact (segment_color h hp wire different atR).symm.trans (onRight.resolve_left different)
  have litL := lit (ends_same h used atL color).2
  exact fill_run ⟨wire,onRight⟩ cl (at_vertex h atR through color)
    (litL _ (at_vertex h atL through color))

theorem fill_rest (h : Spec r n) (mem : j ∈ r.rest) (cl : Flood (Field r j b) P)
    (cut : ∀ u, r.post j = some u → Full r j b P (Segment.selected u))
    (start : ∃ e, e.Used r j ∧ Full r j b P e) : ∀ p, Field r j b p → P p := by
  obtain ⟨e,wire,seed⟩ := start
  have all := h.fibers _ mem _ (coarse h cl cut) ⟨e,wire,fun _ => seed⟩
  rintro p ⟨f,⟨hf,side⟩,h⟩
  exact all f hf side p h

theorem connect_plain (h : Spec r n) (mem : j ∈ r.rest) (unmarked : r.post j = none) :
    Lattice.Connected (Field r j b) := by
  rintro P ⟨x,⟨e,he,run⟩,px⟩ cl
  exact fill_rest h mem cl (by simp [unmarked]) ⟨e,he.1,fill_run he cl run px⟩

theorem fill_half (h : Spec r n) (post : r.post j = some u) (cl : Flood (Field r j b) P)
    (line : Run r j b (Segment.selected u) x) (seed : P x) :
    ∀ p, Field r j b p → P p := by
  have wire : (Segment.selected u).Used r j := (h.marks _ _ post).2.1.wire
  have start := fill_run (e := Segment.selected u)
    ⟨wire,by rw [post,remainder]; exact Or.inl rfl⟩ cl line seed
  apply fill_rest h (h.marks _ _ post).1 cl _ ⟨_,wire,start⟩
  intro t ht
  have eq : t = u := Option.some.inj (ht.symm.trans post)
  rwa [eq]

#print axioms connect_plain
#print axioms fill_half

theorem inactive_main (h : Spec r n) : r.post r.P = none := by
  cases z : r.post r.P with
  | none => rfl
  | some u => exact False.elim ((h.old (h.marks _ _ z).1).1 rfl)

theorem inactive_head (h : Spec r n) (i : Bool) : r.post (r.Q i) = none := by
  cases z : r.post (r.Q i) with
  | none => rfl
  | some u => exact False.elim ((h.old (h.marks _ _ z).1).2 i rfl)

def bendPort (r : Kit) (i : Bool) := coord i (r.size.L+8) r.size.L
def armPort (r : Kit) (i : Bool) := coord i (12*r.size.R+20) 0

theorem bend_start (h : Spec r n) (i b : Bool) :
    Run r r.P b (Segment.turn i) (bendPort r i) := by
  have eq : atLine r (Segment.turn i) (front r r.P b (Segment.turn i)) = bendPort r i := by
    cases i <;> simp [atLine,front,selected,inactive_main h,Segment.turn,baseX,baseY,bendPort,
      elbow,source,along,across,Grid.Scale.row_one]
  rw [← eq]
  exact (endpoints h _ _ _).1

theorem arm_start (h : Spec r n) (i b : Bool) :
    Run r (r.Q i) b (Segment.start i) (armPort r i) := by
  have eq : atLine r (Segment.start i) (front r (r.Q i) b (Segment.start i)) = armPort r i := by
    cases i <;> simp [atLine,front,selected,inactive_head h,Segment.start,baseX,baseY,armPort,
      source,along,across,Grid.Scale.row_zero]
  rw [← eq]
  exact (endpoints h _ _ _).1

theorem fill_main (h : Spec r n) (cl : Flood (Field r r.P b) P)
    (seed : ∀ i, P (bendPort r i)) : ∀ p, Field r r.P b p → P p := by
  have all := h.center _ (coarse h cl (by simp [inactive_main h]))
    (fun i mem => fill_run ⟨h.joins i,mem⟩ cl (bend_start h i b) (seed i))
  rintro p ⟨f,⟨hf,side⟩,run⟩
  exact all f hf side p run

theorem fill_arm (h : Spec r n) (cl : Flood (Field r (r.Q i) b) P)
    (seed : P (armPort r i)) : ∀ p, Field r (r.Q i) b p → P p := by
  have all := h.tails i _ (coarse h cl (by simp [inactive_head h]))
    (fun mem => fill_run ⟨h.forks i,mem⟩ cl (arm_start h i b) seed)
  rintro p ⟨f,⟨hf,side⟩,run⟩
  exact all f hf side p run

#print axioms fill_main
#print axioms fill_arm
end Upper.Forge
