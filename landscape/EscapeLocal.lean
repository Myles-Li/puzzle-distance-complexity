/-
SPDX-License-Identifier: MIT
在以空格为中心、半径 r 的范围内执行双换位。靠边时把局部正方形截入棋盘，
仍可用边长不少于五的局部版本，步数仅随半径增长。
-/
import EscapeTrail
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

def width (n r : Nat) := min n (2*r+5)
def startAt (n r i : Nat) := min (i-r) (n-width n r)

theorem interval (n r i : Nat) (size : 5≤n) :
    5≤width n r ∧ width n r≤2*r+5 ∧ startAt n r i+width n r≤n ∧
      ∀ j, j<n → i≤j+r → j≤i+r → startAt n r i≤j ∧ j<startAt n r i+width n r := by
  unfold startAt width
  simp only [Nat.min_def]
  split <;> split <;> refine ⟨by omega,by omega,by omega,?_⟩ <;> intros <;> omega

def corner (n r : Nat) (a : XY) := (startAt n r (raw a).1,startAt n r (raw a).2)

theorem rectangle (n r : Nat) (a : XY) (size : 5≤n) :
    SlideCore.fits n (corner n r a) (width n r) (width n r) := by
  have hi := interval n r (raw a).1 size
  have hj := interval n r (raw a).2 size
  exact ⟨hi.1,hi.1,hi.2.2.1,hj.2.2.1⟩

theorem fits_near (size : 5≤n) (ha : InBoard n a) (hb : InBoard n b)
    (near : md a b≤r) :
    SlideCore.within (corner n r a) (width n r) (width n r) (raw b) := by
  have hi := (interval n r (raw a).1 size).2.2.2 (raw b).1
  have hj := (interval n r (raw a).2 size).2.2.2 (raw b).2
  have p : pos (raw a)=a := pos_cell ha
  have q : pos (raw b)=b := pos_cell hb
  have small : md (pos (raw a)) (pos (raw b))≤r := by rw [p,q]; exact near
  have inside : InBoard n (pos (raw b)) := by rw [q]; exact hb
  simp only [pos,InBoard,md] at small inside
  have i := hi (by omega) (by omega) (by omega)
  have j := hj (by omega) (by omega) (by omega)
  exact ⟨i.1,i.2,j.1,j.2⟩

theorem near_pair (size : 5≤n) (ok : Filled n x)
    (ha : InBoard n a) (hb : InBoard n b) (hc : InBoard n c)
    (sa : x.2≠a) (sb : x.2≠b) (sc : x.2≠c) (ab : a≠b) (bc : b≠c)
    (na : md x.2 a≤r) (nb : md x.2 b≤r) (nc : md x.2 c≤r) :
    ∃ k, k≤2816*(4*r+10) ∧ Walk (RealEdge n) x k (image (swap b c) (image (swap a b) x)) := by
  have hs := ok.1.blank
  have g := rectangle n r x.2 size
  have z : md x.2 x.2≤r := by simp [md]
  have u := fits_near size hs ha na
  have v := fits_near size hs hb nb
  have w := fits_near size hs hc nc
  have path := SlideCore.Lane.two_pairs id g (fits_near size hs hs z) u v v w
    (cell_ne hs ha sa) (cell_ne hs hb sb) (cell_ne hs hb sb) (cell_ne hs hc sc)
    (cell_ne ha hb ab) (cell_ne hb hc bc)
  obtain ⟨k,price,real⟩ := timed_pair ok ha hb hb hc path
  have limit := (interval n r 0 size).2.1
  exact ⟨k,by omega,real⟩

#print axioms near_pair
end Geo.Basin.Exit
