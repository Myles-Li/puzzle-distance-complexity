-- 交点局部补偿。跨竖线交点时，取上端横向相邻的两格作附加交换。
import sparse.BoxAux
namespace SharedGrid
open SlideCore SharedLine SlideNet

variable {n k x y i j : Nat}

theorem not_used (_hk : 13 ≤ k) {r c : Nat} (r3 : r%k=3 ∨ r%k=7)
    (c3 : c%k=3 ∨ c%k=5 ∨ c%k=7 ∨ c%k=9) : ¬Safe k (r,c) := by
  intro valid
  rcases valid with core|row|col
  · have h : 11 ≤ r%k := core.2.2.1
    omega
  · change r%k=4 ∨ r%k=8 at row
    omega
  · change c%k=4 ∨ c%k=8 at col
    omega

theorem upper_aux (hk : 13 ≤ k) (hn : k*k ≤ n) (hx : x < k*k) (hy : y < k*k)
    (xx : x%k = 3 ∨ x%k = 7) (yy : stripe k y) :
    Aux n (Safe k) (x,y) (x+2,y) 10 := by

  have yl := bmake y k
  have bound (z : Nat) (hz : z < k*k) (low : z%k ≤ 8) : z+5 ≤ n := by
    have a := bgrow (axis hz hk) (show z%k+4 < k from by omega)
    have b := bmake z k
    unfold block at *
    omega
  unfold stripe at yy
  have bx := bound x hx (by omega)
  have cy := bound y hy (by omega)
  have pos : 0 < y := by have := Nat.mod_le y k;omega
  have adj : (y-1)%k=3 ∨ (y-1)%k=7 := by
    have eq : y-1=block k (y/k) (y%k-1) := by unfold block at *;omega
    rw [eq,bmod (by omega)]
    omega
  have adj' : (y+1)%k=5 ∨ (y+1)%k=9 := by
    have eq : y+1=block k (y/k) (y%k+1) := by unfold block at *;omega
    rw [eq,bmod (by omega)]
    omega
  refine ⟨(x,y-1),5,5,(x,y-1),(x,y+1),?_,by decide,?_,?_,?_,?_,
    not_used hk xx (by omega),not_used hk xx (by omega),?_⟩
  all_goals first | (simp only [fits,within]; omega) | (intro e; have z : y-1=y+1 := congrArg Prod.snd e; omega)

theorem reverse_aux {s t : Cell} {safe : Cell → Prop} {u : Nat}
    (h : Aux n safe s t u) : Aux n safe t s u := by
  obtain ⟨a,b,c,d,e,f,g,l,r,z⟩ := h
  exact ⟨a,b,c,d,e,f,g,r,l,z⟩

theorem vaux (hk : 13 ≤ k) (hn : k*k ≤ n) (hi : 0 < i)
    (hj : i+1 ≤ vw k) (eq : lane (thin k) i = lane (thin k) (i+1))
    (ne : dist (vertical k (i+1)) (vertical k i) ≠ 1) :
    Aux n (Safe k) (vertical k (i+1)) (vertical k i) 10 := by
  have iv := v_inside hk (show i ≤ vw k by omega)
  have iu := v_inside hk hj
  simp only [inside,vertical,eq] at iv iu
  have stripe := station_stripe hk (lane (thin k) (i+1))
  simp only [dist,vertical,eq] at ne
  simp only [vertical,eq]
  have step := vstep hk hi eq
  dsimp only at step
  rcases step with ⟨_,u|⟨u,r⟩⟩|⟨_,u|⟨u,r⟩⟩
  · omega
  · rw [u]; exact reverse_aux (upper_aux hk hn iv.1 iv.2 r stripe)
  · omega
  · rw [u]; exact upper_aux hk hn iu.1 iu.2 r stripe

end SharedGrid

