-- SPDX-License-Identifier: MIT
-- 主盘与小盘的门口编号。第一个门在下沿，其余门由商和余数唯一指定。
import SnakeCircuit
import StairBase
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1100000
variable {p q z u v : Pos} {t n N i j : Nat}

def gate (n N t : Nat) (i : Fin (t+1)) : Pos :=
  if i.val=0 then main n N else
  post (row ((i.val-1)/cols N)) ((i.val-1)%cols N)

structure Site (N j i : Nat) : Prop where
  vert : j<2*rows N
  horiz : i<cols N

structure Space (n N t : Nat) : Prop where
  toFit : Fit n N
  room : 256*t≤N*N

theorem Space.decode (s : Space n N t) {j : Nat} (m : j<t) :
    Site N (j/cols N) (j%cols N) := by
  have a := capacity s.toFit.big
  have b := s.room
  have pos : 0<cols N := by have := s.toFit.big; unfold cols; omega
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by omega),Nat.mod_lt _ pos⟩

theorem Site.range (b : 64≤N) (h : Site N j i) :
    10≤row j ∧ row j≤low (rows N) ∧ 4≤slot i ∧ slot i+1<(N:Int)-1 := by
  obtain ⟨x,y⟩ := h
  unfold row low slot cols at *
  omega

theorem lower (a : Old n u p) :
    u.1-n<p.1 ∧ p.1≤u.1 ∧ u.2-n<p.2 ∧ p.2≤u.2 := by
  simp only [Old,InBoard,undo] at a; omega

theorem main_place (f : Fit n N) (a : Old n (main n N) p) :
    InBoard N p ∧ p≠corner N := by
  have x := lower a
  have := f.small
  have := f.big
  unfold main at x
  exact ⟨by unfold InBoard; omega,fun e => by rw [e] at x; unfold corner at x; omega⟩

theorem small_place (f : Fit n N) (s : Site N j i)
    (a : Old 3 (post (row j) i) p) : InBoard N p ∧ p≠corner N := by
  have x := lower a
  have y := s.range f.big
  have z := f.space
  unfold post at x
  exact ⟨by unfold InBoard; omega,fun e => by rw [e] at x; unfold corner at x; omega⟩

theorem near_axis (a : Near 1 n u z) :
    u.1-n-3<z.1 ∧ z.1≤u.1+3 ∧ u.2-n-3<z.2 ∧ z.2≤u.2+3 := by
  obtain ⟨v,h,d⟩ := a
  have := lower h
  unfold Geo.md at d; omega

theorem away (f : Fit n N) (s : Site N j i)
    (a : Near 1 n (main n N) z) (b : Near 1 3 (post (row j) i) z) : False := by
  have l := (near_axis a).1
  have u := (near_axis b).2.1
  have y := (s.range f.big).2.1
  have w := f.space.2.1
  unfold main at l
  unfold post at u
  omega

theorem same {d h : Nat}
    (a : Near 1 3 (post (row j) i) z) (b : Near 1 3 (post (row d) h) z) :
    j=d ∧ i=h := by
  have m := near_axis a
  have n := near_axis b
  unfold post row slot at m n
  omega

theorem separation (s : Space n N t) (a b : Fin (t+1))
    (x : Near 1 (sizes n t a) (gate n N t a) z)
    (y : Near 1 (sizes n t b) (gate n N t b) z) : a=b := by
  have u := a.isLt
  have v := b.isLt
  unfold sizes gate at x y
  by_cases ea : a.val=0 <;> by_cases eb : b.val=0
  · exact Fin.ext (ea.trans eb.symm)
  · rw [if_pos ea,if_pos ea] at x
    rw [if_neg eb,if_neg eb] at y
    exact (away s.toFit (s.decode (j:=b.val-1) (by omega)) x y).elim
  · rw [if_pos eb,if_pos eb] at y
    rw [if_neg ea,if_neg ea] at x
    exact (away s.toFit (s.decode (j:=a.val-1) (by omega)) y x).elim
  rw [if_neg ea,if_neg ea] at x
  rw [if_neg eb,if_neg eb] at y
  obtain ⟨d,h⟩ := same x y
  have l := Nat.div_add_mod (a.val-1) (cols N)
  have r := Nat.div_add_mod (b.val-1) (cols N)
  rw [d,h] at l
  exact Fin.ext (by omega)

theorem placement (s : Space n N t) (a : Fin (t+1)) :
    0<sizes n t a ∧ gate n N t a∈around n N ∧
    ∀ z,Old (sizes n t a) (gate n N t a) z → InBoard N z ∧ z≠corner N := by
  rw [sizes,gate]
  by_cases e : a.val=0
  · rw [if_pos e,if_pos e]
    exact ⟨s.toFit.pos,memJoin.mpr (.inl (memJoin.mpr (.inl (floor_main _ _)))),
     fun _ h => main_place s.toFit h⟩
  rw [if_neg e,if_neg e]
  have site := s.decode (j:=a.val-1) (by have := a.isLt; omega)
  exact ⟨by decide, memJoin.mpr (.inl (memJoin.mpr
    (.inr (memJoin.mpr (.inr (ladd_post N site.vert site.horiz)))))),
      fun _ h => small_place s.toFit site h⟩

theorem gate_mem (s : Space n N t) (a : Fin (t+1)) :
    gate n N t a∈route n N := by
  obtain ⟨pos,h,ok⟩ := placement s a
  rw [split s.toFit] at h
  exact (List.mem_cons.mp h).resolve_left (ok _ (MDStair.gate pos _)).2
end MDStair.Snake
#print axioms MDStair.Snake.separation

