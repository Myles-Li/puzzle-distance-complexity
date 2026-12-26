-- 共享运输定理。输入只有尺寸及核心格的无重复访问序列。
import sparse.Displacement
namespace SharedGrid
open SlideCore SharedLine SharedLine.Spot SlideNet
variable {k n N : Nat} {f : Path}

theorem line_cost (hk : 13 ≤ k) (g : Visits k N f) :
    total N (straight N (H0 k N f) (H1 k N f) (V0 k f) (V1 k f)) ≤
      total N (fun j => dist (f (j+1)) (f j)) + N*(7*k) := by
  rw [← total_const,← total_add]
  apply total_mono
  intro j hj
  unfold straight H0 H1 V0 V1
  rw [show N-(N-1-j)=j+1 from by omega,Nat.add_sub_cancel]
  exact event_length hk (g.core (j+1) hj) (g.core j (by omega))

theorem coefficient (hk : 13 ≤ k) (count : N ≤ n*n) :
    N*(7*k) + 2*(N*(2*(2992*localSize k) + 2992*10*(2*k))) ≤ 500000*(n*n*k) := by
  have z : 7*k + 2*(2*(2992*localSize k) + 2992*10*(2*k)) ≤ 500000*k := by
    unfold localSize
    omega
  have u := Nat.mul_le_mul_left N z
  have v := Nat.mul_le_mul_right k count
  rw [Nat.mul_add, Nat.mul_left_comm N 2,Nat.mul_left_comm N 500000] at u
  omega

theorem deliver_run (hk : 13 ≤ k) (hn : k*k ≤ n) (count : N ≤ n*n) (g : Visits k N f)
    (B : Board) :
    ∃ D, Run n B D (f 0) (f N)
      (total N (fun j => dist (f (j+1)) (f j)) + 500000*(n*n*k)) ∧
      ∀ j, j < N → D (post k N f j) = B (pre k N f j) := by
  let goods := fun j => B (pre k N f j)
  have input : ∀ j, j < N → B (Hscatter k N f j) = goods (N-1-j) := by
    intro j hj
    dsimp only [goods,pre]
    rw [show N-1-(N-1-j)=j from by omega]
  obtain ⟨D,r,out⟩ := real_pipeline (g.asDual hk hn)
    (U:=2*k)
    (fun t ht => horizontal_cross hk (g.hs hk ht))
    (fun t ht => vertical_cross hk (g.vs hk ht))
    ((g.core 0 (by omega)).valid hn) (goods:=goods) (A:=B) input
  refine ⟨D,r.weaken ?_,out⟩
  have h1 := line_cost hk g
  have h2 := coefficient hk count
  omega

theorem delivery : Delivery 500000 := by
  intro n k N f hk hn count visits
  have large : 10*(n*n*k) ≤ 500000*(n*n*k) := Nat.mul_le_mul_right _ (by decide)
  exact ⟨pre k N f, post k N f, pre_homes hk hn visits, post_homes hk hn visits,
    Nat.le_trans (pre_cost hk hn count visits) large,
    Nat.le_trans (post_cost hk hn count visits) large, deliver_run hk hn count visits⟩

#print axioms delivery
end SharedGrid
