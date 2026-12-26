-- SPDX-License-Identifier: MIT
import LaneGroup
/-!
任意矩形中两个换位的合成、带奇偶补偿的空格移动。
只使用 SlideCore.Run 的相邻滑步语义。常数刻意取松，以缩短证明。
-/
namespace SlideCore
namespace Lane

variable {n h w : Nat} {o s x y z : Cell}

theorem in_bounds (g : fits n o h w) (hs : within o h w s) : inside n s :=
  ⟨Nat.lt_of_lt_of_le hs.2.1 g.2.2.1,Nat.lt_of_lt_of_le hs.2.2.2 g.2.2.2⟩

-- 先交换 x、y，再交换 y、z。允许 x=z。
theorem common (g : fits n o h w) (hs : within o h w s)
    (hx : within o h w x) (hy : within o h w y) (hz : within o h w z)
    (sx : s ≠ x) (sy : s ≠ y) (sz : s ≠ z)
    (xy : x ≠ y) (yz : y ≠ z) (B : Board) :
    Run n B (swap y z (swap x y B)) s s (1408*(h+w)) := by
  by_cases e : x = z
  · subst z
    rw [swap_comm y x,swap_twice]
    exact .stop (in_bounds g hs)
  have T : Triple o h w s z y x :=
    ⟨hs,hz,hy,hx,⟨sz,sy,sx⟩,Ne.symm yz,Ne.symm e,Ne.symm xy⟩
  rw [swap_comm x y,swap_comm y z]
  exact T.tricycle g B

theorem two_pairs : DoubleSwap 2816 := by
  intro n o h w s a b c d B g hs ha hb hc hd sa sb sc sd ab cd
  by_cases eq : b = c
  · subst c
    exact (common g hs ha hb hd sa sb sd ab cd B).weaken
      (Nat.mul_le_mul_right _ (by decide))
  · have p := common g hs ha hb hc sa sb sc ab eq B
    have q := common g hs hb hc hd sb sc sd eq cd (swap b c (swap a b B))
    have r := p.trans q
    rw [swap_twice,← Nat.add_mul] at r
    exact r

theorem exchange_goal (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (B : Board) :
    swap x y (swap y z (swap x y B)) = swap x z B := by
  have b := Ne.symm xz
  have c := Ne.symm yz
  funext p
  by_cases ex : p = x
  · subst p; simp (disch := assumption) only [sw_left,sw_right,sw_away]
  by_cases ey : p = y
  · subst p; simp (disch := assumption) only [sw_left,sw_right,sw_away]
  by_cases ez : p = z
  · subst p; simp (disch := assumption) only [sw_left,sw_right,sw_away]
  simp (disch := assumption) only [sw_left,sw_away]

theorem blank : BlankJump 2992 := by
  intro n o h w s t u v B g hs ht hu hv st _ _ tu tv uv
  unfold jump
  by_cases co : sameColor s t
  · rw [if_pos co]
    have ct := (same_iff s t).mp co
    obtain ⟨x,hx,xs,c⟩ := fresh g s hs (1-color s) (by omega)
    have cl := color_lt s
    have px : color s ≠ color x := by omega
    have py : color x ≠ color t := by rw [← ct]; exact Ne.symm px
    have a := odd_hop g hs hx (codd px) B
    have b := odd_hop g hx ht (codd py) (swap s x B)
    have d := two_pairs (swap x t (swap s x B)) g ht hs hx hu hv
      (Ne.symm st) (Ne.symm (cdiff py)) tu tv (Ne.symm xs) uv
    have run := (a.trans b).trans d
    rw [exchange_goal (Ne.symm xs) st (cdiff py),← Nat.add_mul,← Nat.add_mul] at run
    exact run
  · rw [if_neg co]
    exact (odd_hop g hs ht co B).weaken (Nat.mul_le_mul_right _ (by decide))

end Lane

theorem local_transport : BlankJump 2992 ∧ DoubleSwap 2992 := by
  refine ⟨Lane.blank,?_⟩
  intro n o h w s a b c d B g hs ha hb hc hd sa sb sc sd ab cd
  exact (Lane.two_pairs B g hs ha hb hc hd sa sb sc sd ab cd).weaken
    (Nat.mul_le_mul_right _ (by decide))

theorem transport_exists : ∃ K, BlankJump K ∧ DoubleSwap K := ⟨2992,local_transport⟩

#print axioms local_transport

end SlideCore

