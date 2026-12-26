/-
SPDX-License-Identifier: MIT
实走长度版的带补偿空格交换。若起止异色，直接净交换；同色时附一对不触及终点的换位。
补偿可以涉及空格原位。局部换位和长度界与空格原位是否重合的细节在此分开。
-/
import BasinAccess
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

theorem timed_pair {u : SlideCore.Cell}
    (hx : Filled n x) (ha : InBoard n a) (hb : InBoard n b)
    (hc : InBoard n c) (hd : InBoard n d)
    (path : SlideCore.Run n id
      (SlideCore.swap (raw c) (raw d) (SlideCore.swap (raw a) (raw b) id))
      (raw x.2) u k) :
    ∃ l, l≤k ∧ Walk (RealEdge n) x l (image (swap c d) (image (swap a b) x)) := by
  obtain ⟨y,l,ok,route,price,_,num,blank⟩ := trace_run path hx rfl
  have identify (u v : XY) (hu : InBoard n u) (hv : InBoard n v)
      (e : SlideCore.exchange (raw a) (raw b)
        (SlideCore.exchange (raw c) (raw d) (raw v))=raw u) :
      v=swap c d (swap a b u) := by
    apply cell_inj hv (swap_valid hc hd (swap_valid ha hb hu))
    unfold raw at e
    rw [cell_swap hc hd (swap_valid ha hb hu),cell_swap ha hb hu,←e,
      SlideCore.exchange_twice,SlideCore.exchange_twice]
  have eq : y=image (swap c d) (image (swap a b) x) := by
    refine Prod.ext ?_ (identify _ _ hx.1.blank ok.1.blank blank)
    funext i
    exact identify _ _ (hx.1.labeled i) (ok.1.labeled i) (num i)
  exact ⟨l,price,eq ▸ route⟩

theorem timed_one {u : SlideCore.Cell}
    (hx : Filled n x) (ha : InBoard n a) (hb : InBoard n b)
    (path : SlideCore.Run n id (SlideCore.swap (raw a) (raw b) id) (raw x.2) u k) :
    ∃ l, l≤k ∧ Walk (RealEdge n) x l (image (swap a b) x) := by
  obtain ⟨y,l,ok,route,price,_,num,blank⟩ := trace_run path hx rfl
  have identify (u v : XY) (hu : InBoard n u) (hv : InBoard n v)
      (e : SlideCore.exchange (raw a) (raw b) (raw v)=raw u) : v=swap a b u := by
    apply cell_inj hv (swap_valid ha hb hu)
    unfold raw at e
    rw [cell_swap ha hb hu,←e,SlideCore.exchange_twice]
  have eq : y=image (swap a b) x := by
    refine Prod.ext ?_ (identify _ _ hx.1.blank ok.1.blank blank)
    funext i
    exact identify _ _ (hx.1.labeled i) (ok.1.labeled i) (num i)
  exact ⟨l,price,eq ▸ route⟩


-- 同色时只要求补偿两端与新空格不同。插入两段异色交换，在新空格旁成对复原。
open SlideCore.Lane in
theorem even_jump {s t u v : SlideCore.Cell}
    (g : SlideCore.fits n (0,0) n n)
    (hs : SlideCore.within (0,0) n n s) (ht : SlideCore.within (0,0) n n t)
    (hu : SlideCore.within (0,0) n n u) (hv : SlideCore.within (0,0) n n v)
    (st : s≠t) (tu : t≠u) (tv : t≠v) (uv : u≠v) (same : SlideCore.sameColor s t) :
    SlideCore.Run n id (SlideCore.swap u v (SlideCore.swap s t id)) s t (5984*n) := by
  have ct := (same_iff _ _).mp same
  obtain ⟨w,hw,ws,eq⟩ := fresh g s hs (1-color s) (by omega)
  have cs := color_lt s
  have left : color s≠color w := by omega
  have right : color w≠color t := by omega
  have a := odd_hop g hs hw (codd left) id
  have b := odd_hop g hw ht (codd right) (SlideCore.swap s w id)
  have c := two_pairs (SlideCore.swap w t (SlideCore.swap s w id)) g ht hs hw hu hv
    (Ne.symm st) (Ne.symm (cdiff right)) tu tv (Ne.symm ws) uv
  have path := (a.trans b).trans c
  rw [exchange_goal (Ne.symm ws) st (cdiff right)] at path
  exact path.weaken (by omega)

def swapBlank (x : Normal n) (t : XY) := image (swap x.2 t) x

theorem jump (large : 5≤n) (ok : Filled n x) (ht : InBoard n t) (st : x.2≠t)
    (ha : InBoard n a) (hb : InBoard n b) (ta : t≠a) (tb : t≠b) (ab : a≠b) :
    ∃ l, l≤5984*n ∧ (Walk (RealEdge n) x l (swapBlank x t) ∨
      Walk (RealEdge n) x l (image (swap a b) (swapBlank x t))) := by
  have g : SlideCore.fits n (0,0) n n := by simp [SlideCore.fits,large]
  have hs := ok.1.blank
  by_cases same : SlideCore.sameColor (raw x.2) (raw t)
  · have path := even_jump g (cell_ok hs) (cell_ok ht) (cell_ok ha) (cell_ok hb)
      (cell_ne hs ht st) (cell_ne ht ha ta) (cell_ne ht hb tb) (cell_ne ha hb ab) same
    obtain ⟨l,cost,route⟩ := timed_pair ok hs ht ha hb path
    exact ⟨l,cost,.inr route⟩
  have path := SlideCore.Lane.odd_hop g (cell_ok hs) (cell_ok ht) same id
  obtain ⟨l,cost,route⟩ := timed_one ok hs ht path
  exact ⟨l,by omega,.inl route⟩

#print axioms jump
end Geo.Basin.Exit
