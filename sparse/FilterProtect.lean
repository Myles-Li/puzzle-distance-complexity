-- 两个严格跨箱供给量和两端保护额均为静态命中检验。
import sparse.FilterCut
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated
open SampleFlux (Cut)
variable {n N i j M k b R s J W L a d r t u x y h c : Nat} {p q : Cell}
    {C D : Cell → Prop} {A : Board}
variable (g : Guide n k b R s J W)

noncomputable def supplyH (t r a i j : Nat) :=
  g.cut t r (W/2) (fun p => p=(a,j)) (fun p => p.2=i)
noncomputable def supplyV (t r a i j : Nat) :=
  g.cut t r (W/2) (fun p => p.1=i) (fun p => p=(j,a))
noncomputable def region (post : Bool) (t r L : Nat) (C : Cell → Prop) :=
  if post then g.cut t r L (fun _ => True) C else g.cut t r L C (fun _ => True)
noncomputable def guarded (post : Bool) (t r : Nat) (p : Cell) :=
  g.region post t r (W/2) (fun q => q=p)

def supplyMean (k R J W : Nat) := R*R*(W/2)*(quantity R J W*k)
def degreeMean (k R J W : Nat) := R*R*(W/2)*(quantity R J W*(k*k))
def normalMean (k R J W : Nat) := R*R*W*(quantity R J W*(k*k))

theorem hit_H (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) (t : Nat) :
    (g.supplyH t r a i j).center n=supplyMean k R J W := by
  obtain ⟨left,right⟩ := g.cut_sizes r2 (Nat.div_le_self W 2) t (fun p => p=(a,j)) (fun p => p.2=i)
  rw [supplyH,Cut.center,left,right,one_site (show inside k (a,j) from ⟨ak,jk⟩),col_cells ik,
    Nat.mul_one];rfl

theorem hit_V (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) (t : Nat) :
    (g.supplyV t r a i j).center n=supplyMean k R J W := by
  obtain ⟨left,right⟩ := g.cut_sizes r2 (Nat.div_le_self W 2) t (fun p => p.1=i) (fun p => p=(j,a))
  rw [supplyV,Cut.center,left,right,one_site (show inside k (j,a) from ⟨jk,ak⟩),row_cells ik]
  simp only [supplyMean,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem hit_region (r2 : r<2) (lw : L≤W) (t : Nat) (post : Bool) (C : Cell → Prop) :
    (g.region post t r L C).center n=R*R*L*(quantity R J W*(k*k))*cells k C := by
  unfold region
  split
  · obtain ⟨left,right⟩ := g.cut_sizes r2 lw t (fun _ => True) C
    rw [Cut.center,left,right,all_cells]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  obtain ⟨left,right⟩ := g.cut_sizes r2 lw t C (fun _ => True)
  rw [Cut.center,left,right,all_cells]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem hit_degree (r2 : r<2) (pk : inside k p) (t : Nat) (post : Bool) :
    (g.guarded post t r p).center n=degreeMean k R J W := by
  rw [guarded,g.hit_region r2 (Nat.div_le_self _ _),one_site pk,Nat.mul_one];rfl

theorem pin (h : g.active A x) :
    (g.offers A).pin x=true ↔ (g.L x).serial<W/2 := by
  simp [offers,protect,h]

theorem at_H (tg : t<bursts R J) (r2 : r<2) (a i j : Nat) (A : Board) :
    (g.supplyH t r a i j).count n A ≤ total (n*n) ((g.offers A).rowHits t r a i j) := by
  rw [supplyH,g.observed tg r2]
  apply total_mono
  intro x _
  by_cases hit : g.eligible A t r (W/2) (fun p => p=(a,j)) (fun p => p.2=i) x
  · rw [yes hit,Offers.rowHits,if_pos ⟨hit.2.1,(g.pin hit.1).mpr hit.2.2.1,hit.2.2.2⟩]
    omega
  rw [no hit];exact Nat.zero_le _

theorem at_V (tg : t<bursts R J) (r2 : r<2) (a i j : Nat) (A : Board) :
    (g.supplyV t r a i j).count n A ≤ total (n*n) ((g.offers A).colHits t r a i j) := by
  rw [supplyV,g.observed tg r2]
  apply total_mono
  intro x _
  by_cases hit : g.eligible A t r (W/2) (fun p => p.1=i) (fun p => p=(j,a)) x
  · rw [yes hit,Offers.colHits,if_pos ⟨hit.2.1,(g.pin hit.1).mpr hit.2.2.1,hit.2.2.2.2,hit.2.2.2.1⟩]
    omega
  rw [no hit];exact Nat.zero_le _

def protectedOK (A : Board) (c : Nat) :=
  (∀ t r a i j, t<bursts R J → r<2 → a<k → i<k → j<k →
    c≤(g.supplyH t r a i j).count n A ∧ c≤(g.supplyV t r a i j).count n A) ∧
  (∀ t r p, t<bursts R J → r<2 → inside k p → ∀ side, (g.guarded side t r p).count n A≤W)

theorem enough (h : g.protectedOK A c) : (g.offers A).Plenty (n*n) c := by
  constructor
  · intro t a r i j tg ak r2 ik jk _
    exact Nat.le_trans (h.1 t r a i j tg r2 ak ik jk).1 (g.at_H tg r2 _ _ _ _)
  intro t a r i j tg ak r2 ik jk _
  exact Nat.le_trans (h.1 t r a i j tg r2 ak ik jk).2 (g.at_V tg r2 _ _ _ _)

#print axioms enough
#print axioms hit_degree
end Ticket.Guide
