-- 保护供给、保护叶和任意层的区域数量均由同一计数公式得出。
import sparse.CrossFilter
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)


def amount (t : Nat) := (Cut g.z).width t
noncomputable def supplyH (t r a i j : Nat) :=
  g.cut t r (g.amount t/2) (fun p => face D p=Rated.Mixed.rot r (a,j))
    (fun p => (Rated.Mixed.rot r (face D p)).2=i)
noncomputable def supplyV (t r a i j : Nat) :=
  g.cut t r (g.amount t/2) (fun p => (Rated.Mixed.rot r (face D p)).1=i)
    (fun p => face D p=Rated.Mixed.rot r (j,a))
noncomputable def region (post : Bool) (t r L : Nat) (U : Cell → Prop) :=
  if post then g.cut t r L (fun _ => True) U else g.cut t r L U (fun _ => True)
noncomputable def guarded (post : Bool) (t r : Nat) (p : Cell) :=
  g.region post t r (g.amount t/2) (fun q => q=p)

def supplyMean (k R Q W : Nat) := R*(W/2)*R*(quantity R Q*(R*k))

theorem hit_H (tz : t<blocks R J) (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) :
    (g.supplyH t r a i j).center n=supplyMean k R Q (g.amount t) := by
  obtain ⟨left,right⟩ := g.cut_sizes tz r2 (Nat.div_le_self (g.amount t) 2)
    (fun p => face D p=Rated.Mixed.rot r (a,j)) (fun p => (Rated.Mixed.rot r (face D p)).2=i)
  rw [supplyH,SampleFlux.Cut.center,left,right,
    whole_box g.sq (show inside k (a,j) from ⟨ak,jk⟩), (whole_band g.sq ik r).2]
  rfl

theorem hit_V (tz : t<blocks R J) (r2 : r<2) (ak : a<k) (ik : i<k) (jk : j<k) :
    (g.supplyV t r a i j).center n=supplyMean k R Q (g.amount t) := by
  obtain ⟨left,right⟩ := g.cut_sizes tz r2 (Nat.div_le_self (g.amount t) 2)
    (fun p => (Rated.Mixed.rot r (face D p)).1=i) (fun p => face D p=Rated.Mixed.rot r (j,a))
  rw [supplyV,SampleFlux.Cut.center,left,right,
    whole_box g.sq (show inside k (j,a) from ⟨jk,ak⟩),(whole_band g.sq ik r).1]
  simp only [supplyMean,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem big_size (k : Nat) (sq : D*D=R) : k*D*(k*D)=k*k*R := by
  rw [←sq];simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem hit_region (tz : t<blocks R J) (r2 : r<2) (lw : L≤g.amount t)
    (post : Bool) (U : Cell → Prop) :
    (g.region post t r L U).center n=L*quota k R Q*cells (k*D) U := by
  unfold region
  split
  · obtain ⟨left,right⟩ := g.cut_sizes tz r2 lw (fun _ => True) U
    rw [SampleFlux.Cut.center,left,right,all_cells,big_size k g.sq]
    simp only [quota,seats,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  obtain ⟨left,right⟩ := g.cut_sizes tz r2 lw U (fun _ => True)
  rw [SampleFlux.Cut.center,left,right,all_cells,big_size k g.sq]
  simp only [quota,seats,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem hit_degree (tz : t<blocks R J) (r2 : r<2) (pk : inside (k*D) p) (post : Bool) :
    (g.guarded post t r p).center n=g.amount t/2*quota k R Q := by
  rw [guarded,g.hit_region tz r2 (Nat.div_le_self _ _),one_site pk,Nat.mul_one]

theorem pin (h : g.active A x) (e : (g.offers A).group x=block 2 t r) (r2 : r<2) :
    (g.offers A).pin x=true ↔ g.offset A x<g.amount t/2 := by
  change g.classAt A x=_ at e
  change g.protect A x=true ↔ _
  rw [protect,if_pos h,e,bdiv r2,decide_eq_true_iff];rfl

theorem at_H (tg : t<blocks R J) (r2 : r<2) (a i j : Nat) (A : Board) :
    (g.supplyH t r a i j).count n A ≤ total (n*n) (rowHits k D (g.offers A) t r a i j) := by
  rw [supplyH,g.observed tg r2]
  apply total_mono
  intro x _
  by_cases hit : g.eligible A t r (g.amount t/2) (fun p => face D p=Rated.Mixed.rot r (a,j))
      (fun p => (Rated.Mixed.rot r (face D p)).2=i) x
  · rw [yes hit,rowHits,if_pos ⟨hit.2.1,(g.pin hit.1 hit.2.1 r2).mpr hit.2.2.1,hit.2.2.2⟩]
    omega
  rw [no hit];exact Nat.zero_le _

theorem at_V (tg : t<blocks R J) (r2 : r<2) (a i j : Nat) (A : Board) :
    (g.supplyV t r a i j).count n A ≤ total (n*n) (colHits k D (g.offers A) t r a i j) := by
  rw [supplyV,g.observed tg r2]
  apply total_mono
  intro x _
  by_cases hit : g.eligible A t r (g.amount t/2) (fun p => (Rated.Mixed.rot r (face D p)).1=i)
      (fun p => face D p=Rated.Mixed.rot r (j,a)) x
  · rw [yes hit,colHits,if_pos
      ⟨hit.2.1,(g.pin hit.1 hit.2.1 r2).mpr hit.2.2.1,hit.2.2.2.2,hit.2.2.2.1⟩]
    omega
  rw [no hit];exact Nat.zero_le _

def protectedOK (A : Board) (c : Nat) :=
  (∀ t r a i j, t<blocks R J → r<2 → a<k → i<k → j<k →
    c≤(g.supplyH t r a i j).count n A ∧ c≤(g.supplyV t r a i j).count n A) ∧
  (∀ t r p, t<blocks R J → r<2 → inside (k*D) p → ∀ side,
    (g.guarded side t r p).count n A≤g.amount t)

theorem enough (h : g.protectedOK A c) : Plenty (g.offers A) (n*n) c := by
  constructor
  · intro t a r i j tg ak r2 ik jk _
    exact Nat.le_trans (h.1 t r a i j tg r2 ak ik jk).1 (g.at_H tg r2 _ _ _ _)
  intro t a r i j tg ak r2 ik jk _
  exact Nat.le_trans (h.1 t r a i j tg r2 ak ik jk).2 (g.at_V tg r2 _ _ _ _)

#print axioms enough
#print axioms hit_degree
end Ticket.Fold.Guide

