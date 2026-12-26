-- 匹配同父结点时，两微箱原点均在同一个大方块内。虚位次按全盘直径收费。
import sparse.RegionTree
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat} {p q u v : Cell}

theorem region_axis (ps : 0<t) (xB : x<b) :
    block b i x = (i/t)*(t*b) + ((i%t)*b+x) ∧ (i%t)*b+x<t*b := by
  have z : block b i x=block b (block t (i/t) (i%t)) x := by rw [bmake]
  refine ⟨z.trans ?_,bgrow (Nat.mod_lt _ ps) xB⟩
  simp only [block,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem region_distance (f : Pieces k h) (mesh : Mesh k b R s)
    (ih : i≤h) (hu : inside R u) (hv : inside R v)
    (eq : f.reduce i p=f.reduce i q) :
    dist (cornerAt b s p u) (cornerAt b s q v)≤2*(b*f.side i) := by
  obtain ⟨r,c⟩ := Prod.mk.inj eq
  obtain ⟨d1,s1⟩ := region_axis (i:=p.1) (f.size i ih) (mesh.small hu.1)
  obtain ⟨d2,s2⟩ := region_axis (i:=p.2) (f.size i ih) (mesh.small hu.2)
  obtain ⟨e1,t1⟩ := region_axis (i:=q.1) (f.size i ih) (mesh.small hv.1)
  obtain ⟨e2,t2⟩ := region_axis (i:=q.2) (f.size i ih) (mesh.small hv.2)
  rw [cornerAt,cornerAt,d1,d2,e1,e2,r,c,Nat.mul_comm b]
  exact base_box _ _ s1 s2 t1 t2

def beacon (post : Bool) (b s J : Nat) (seq : Nat → Season R) (x : Nat) (p : Cell) :=
  cornerAt b s p (label seq J (x/2) (if post then 1-(x%2) else x%2))
def landing (post : Bool) (k W b s J : Nat) (seq : Nat → Season R) :=
  if post then backSide k W J b s seq else front k W J b s seq

theorem landed (z : Full k W G) (post : Bool) (b s J : Nat) (seq : Nat → Season R)
    (iy : y<live k W G) :
    landing post k W b s J seq y =
      beacon post b s J seq (grp k W G y) (seatCell k W G y) := by
  have p := (z.stub iy).2.1
  rw [beacon,grp,seatCell,if_pos iy,if_pos iy,bdiv p,bmod p]
  unfold landing;split <;>rfl

theorem inside_landing (z : Full k W G) (post : Bool) (J : Nat) (seq : Nat → Season R)
    (mesh : Mesh k b R s) (fit : k*b<n) (y : Nat) :
    inside n (landing post k W b s J seq y) := by
  have c : inside k (decode k W y).cell :=
    square_inside (Nat.mod_lt _ (Nat.mul_pos z.kpos z.kpos))
  have go (i j) := mesh.ref c (label_ok seq J i j)
  have v (i j) : inside n (cornerAt b s (decode k W y).cell (label seq J i j)) :=
    ⟨Nat.lt_trans (go i j).1 fit,Nat.lt_trans (go i j).2 fit⟩
  unfold landing
  split <;> exact v _ _

#print axioms region_distance
end Ticket
