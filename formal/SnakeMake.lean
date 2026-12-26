-- SPDX-License-Identifier: MIT
-- 验证任一下沿、行带或回程格均避开主盘和全部小盘的非关口部分。
import SnakePosts
namespace MDStair.Snake
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 1400000
variable {p : Pos} {n N t i j : Nat}

theorem outside_main (f : Fit n N) (w : p∈around n N ∨ p=diag N) :
    ¬ Core n (main n N) p := by
  rintro ⟨m,ne⟩
  have a := lower m
  have b := f.small
  have c := f.space.2.1
  have d := f.big
  have pos := f.pos
  unfold main at a
  rcases w with mem|eq
  · rcases memJoin.mp mem with h|h
    · rcases memJoin.mp h with l|l
      · have k := floor_box f l
        apply ne; apply Prod.ext <;> unfold main <;> omega
      have k := body_box f l
      omega
    have k := (lids f h).2
    omega
  rw [eq] at a
  unfold diag at a; omega

theorem bar_off {j' : Nat} (f : Fit n N) (h : p∈bars (row j') N (cols N))
    (m : Old 3 (post (row j) i) p) : p=post (row j) i := by
  have old := lower m
  obtain ⟨_,_,a,b,w⟩ := bars_box f.space.1 h
  unfold post row slot at old
  unfold row at a b w
  rcases w with eq|⟨i',_,d⟩
  · omega
  unfold Dot slot at d
  apply Prod.ext <;> unfold post row slot <;> omega

theorem outside_site (f : Fit n N) (s : Site N j i) (w : p∈around n N ∨ p=diag N) :
    ¬ Core 3 (post (row j) i) p := by
  rintro ⟨m,ne⟩
  have a := lower m
  have rg := s.range f.big
  have c := f.space.2.1
  unfold post at a
  rcases w with mem|eq
  · rcases memJoin.mp mem with h|h
    · rcases memJoin.mp h with l|l
      · have k := floor_box f l; omega
      rcases memJoin.mp l with u|u
      · have k := left_box f u; omega
      rcases (frame f.space.1 u).2.2.2.2 with eq|eq|⟨j',_,hit⟩
      · omega
      · omega
      exact ne (bar_off f hit m)
    have k := (lids f h).2
    omega
  rw [eq] at a
  unfold diag at a; omega

theorem avoid (s : Space n N t) (a : Fin (t+1))
    (m : p∈corner N::diag N::route n N) :
    ¬Core (sizes n t a) (gate n N t a) p := by
  have h : p∈around n N ∨ p=diag N := by
    rw [split s.toFit]
    simp only [List.mem_cons] at m ⊢
    rcases m with e|e|e <;> simp [e]
  rw [sizes,gate]
  split
  · exact outside_main s.toFit h
  · rename_i x
    exact outside_site s.toFit (s.decode (j:=a.val-1) (by have := a.isLt; omega)) h

def make (n N t : Nat) (hn : 0<n) (big : 64≤N) (small : 4*n≤N)
    (room : 256*t≤N*N) : Ring (sizes n t) N 1 :=
  let f : Fit n N := ⟨hn,big,small⟩
  let s : Space n N t := ⟨f,room⟩
  { o := gate n N t
    cells := route n N
    positive := Nat.succ_pos _
    sides := fun i => (placement s i).1
    big := by omega
    ends := route_shape f
    route := route_chain f
    clean := by rw [←split f]; exact around_unique f
    valid := fun _ h => around_fit f (by rw [split f]; exact List.mem_cons_of_mem _ h)
    gates := gate_mem s
    fits := fun a => (placement s a).2.2
    avoid := fun a _ h => avoid s a h
    sep := fun a b _ => separation s a b }

end MDStair.Snake
#print axioms MDStair.Snake.make

