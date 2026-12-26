/-
SPDX-License-Identifier: MIT
保留 SlideCore.Run 的原始步数上界。整盘上两次不涉及空格的换位
合成一次长度至多 5632n 的真实滑步段。
-/
import BasinPermit
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1150000
variable {n k : Nat} {x y : Normal n} {a b c d : XY}

theorem trace_run {A B : SlideCore.Board} {s t : SlideCore.Cell}
    (path : SlideCore.Run n A B s t k) (hx : Filled n x) (atS : raw x.2=s) :
    ∃ y l, Filled n y ∧ Walk (RealEdge n) x l y ∧ l≤k ∧ raw y.2=t ∧
      (∀ i, B (raw (y.1 i))=A (raw (x.1 i))) ∧ B (raw y.2)=A (raw x.2) := by
  induction path generalizing x with
  | stop _ => exact ⟨x,0,hx,.root,Nat.zero_le _,atS,fun _ => rfl,rfl⟩
  | @step A B s u t _ _ hu adj _ ih =>
    obtain ⟨w,e,toU,mark,blank⟩ := one_slide hx atS hu adj
    obtain ⟨y,l,good,route,bound,last,tiles,z⟩ := ih (advance hx e) toU
    refine ⟨y,l+1,good,Walk.cons e route,by omega,last,?_,?_⟩
    · intro i
      rw [tiles,SlideCore.swap,raw,mark]
    rw [z,SlideCore.swap,raw,blank]

theorem pair_bound (large : 5≤n) (hx : Filled n x)
    (ha : InBoard n a) (hb : InBoard n b) (hc : InBoard n c) (hd : InBoard n d)
    (sa : x.2≠a) (sb : x.2≠b) (sc : x.2≠c) (sd : x.2≠d) (ab : a≠b) (cd : c≠d) :
    ∃ l, l≤5632*n ∧ Walk (RealEdge n) x l (image (fun v => swap c d (swap a b v)) x) := by
  have bounds : SlideCore.fits n (0,0) n n := by simp [SlideCore.fits,large]
  have s := hx.1.blank
  have path := SlideCore.Lane.two_pairs id bounds
    (cell_ok s) (cell_ok ha) (cell_ok hb) (cell_ok hc) (cell_ok hd)
    (cell_ne s ha sa) (cell_ne s hb sb) (cell_ne s hc sc) (cell_ne s hd sd)
    (cell_ne ha hb ab) (cell_ne hc hd cd)
  obtain ⟨y,l,ok,route,price,_,number,blank⟩ := trace_run path hx rfl
  have identify (u v : XY) (hu : InBoard n u) (hv : InBoard n v)
      (e : SlideCore.exchange (raw a) (raw b)
        (SlideCore.exchange (raw c) (raw d) (raw v))=raw u) :
      v=swap c d (swap a b u) := by
    apply cell_inj hv (swap_valid hc hd (swap_valid ha hb hu))
    unfold raw at e
    rw [cell_swap hc hd (swap_valid ha hb hu),cell_swap ha hb hu,←e,
        SlideCore.exchange_twice,SlideCore.exchange_twice]
  have eq : y=image (fun z => swap c d (swap a b z)) x := by
    apply Prod.ext
    · funext i
      exact identify _ _ (hx.1.labeled i) (ok.1.labeled i) (number i)
    exact identify _ _ hx.1.blank ok.1.blank blank
  exact ⟨l,by omega,eq ▸ route⟩

#print axioms pair_bound
end Geo.Basin
