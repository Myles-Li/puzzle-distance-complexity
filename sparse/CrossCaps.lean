-- 原盘保护检验通过时两棵树均满足真实锁定容量。唯一固定的虚提议来自空格标签。
import sparse.CrossRequest
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)
variable (f : Pieces (k*D) h)

theorem spare_lock (post : Bool)
    (z : 0<locked (g.tree f A post) (f.extent (blocks R J) h) x) :
    A (square n x)=corner n := by
  unfold locked at z
  split at z
  · rename_i e
    have off := g.spare f post (Nat.le_refl h) e.2
    have pin : g.protect A x=true := e.1
    simpa [protect,off] using pin
  omega

theorem one_spare (post : Bool) (board : IsBoard n A) :
    total (n*n) (locked (g.tree f A post) (f.extent (blocks R J) h)) ≤ 1 := by
  apply one_sparse
  · intro x _;unfold locked;split <;> omega
  intro x y hx hy ex ey
  have e := board.inj _ _ (square_inside hx) (square_inside hy)
    ((g.spare_lock f post ex).trans (g.spare_lock f post ey).symm)
  rw [←square_eq n x,e,square_eq]

theorem spare_slot (post : Bool) (A : Board) :
    1 ≤ total (n*n) (places (g.tree f A post) h (f.extent (blocks R J) h)) := by
  have low : live k R (rounds R Q)<n*n := by
    rw [←lengths,quota]
    have := g.z.numbers.spare
    omega
  refine Nat.le_trans ?_ (value_below _ low)
  have slot := (f.active (Nat.le_refl h) (g.atlas.seat_ok (live k R (rounds R Q)))
    (g.atlas.group_ok _)).mpr (by rw [group,if_neg (Nat.lt_irrefl _),Nat.mul_comm])
  rw [places,if_pos (show (g.tree f A post).seat h (live k R (rounds R Q))=_ from slot)]
  exact Nat.le_refl _

theorem capacity (post : Bool) (board : IsBoard n A) (yes : g.protectedOK A c) :
    Capacity (g.tree f A post) := by
  intro x
  by_cases real : x<f.extent (blocks R J) h
  · obtain ⟨t,r,p,tg,r2,v,e⟩ := f.describe (Nat.mul_pos g.z.setup.rows g.atlas.pos) (Nat.le_refl h) real
    have tail : f.row h=k*D := by simpa [f.last] using f.square h (Nat.le_refl h)
    have pk : inside (k*D) p := tail ▸ v
    subst x
    have seats := g.atlas.actual g.z.fit (g.offers A) post f (Nat.le_refl h) tg r2 v
    have one : cells (k*D) (f.members h p)=1 := by
      unfold Pieces.members
      simp only [f.bottom]
      exact one_site pk
    rw [one,Nat.mul_one] at seats
    exact Nat.le_trans (g.reserved f post tg r2 v A)
      (Nat.le_trans (yes.2 t r p tg r2 pk post) seats)
  by_cases spare : x=f.extent (blocks R J) h
  · subst x
    exact Nat.le_trans (g.one_spare f post board) (g.spare_slot f post A)
  apply total_mono
  intro i _
  have low : (g.tree f A post).label h i < f.extent (blocks R J) h+1 :=
    f.ok (Nat.le_refl h) ((g.offers A).home post i) _ _
  rw [locked,if_neg (fun e => (show (g.tree f A post).label h i≠x by omega) e.2)]
  exact Nat.zero_le _

#print axioms capacity
end Ticket.Fold.Guide


