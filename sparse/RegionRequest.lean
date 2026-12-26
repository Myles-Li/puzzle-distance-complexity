-- 逐个区域键把标签需求和锁定需求还原成两个子集的命中数。
import sparse.RegionMass
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
open SampleFlux (Cut)
variable {n N i j M k b R s J W L a d r t u x y h c : Nat} {p q : Cell}
    {C D : Cell → Prop} {A : Board}
variable (g : Guide n k b R s J W) (f : Pieces k h)

noncomputable def tree (A : Board) (post : Bool) :=
  (g.offers A).tree g.z.setup.full f (n*n) post

def belong (A : Board) (post : Bool) (t r L : Nat) (C : Cell → Prop) (x : Nat) :=
  g.active A x ∧ (g.offers A).group x=block 2 t r ∧ (g.L x).serial<L ∧
  C ((g.offers A).spot post x)

theorem region_hit (tg : t<bursts R J) (r2 : r<2) (L : Nat) (post : Bool)
    (C : Cell → Prop) (A : Board) :
    (g.region post t r L C).count n A =
      total (n*n) (fun x => indicator (g.belong A post t r L C x)) := by
  cases post <;> simp [region,g.observed tg r2,eligible,belong,Offers.spot]

theorem locate (post : Bool) (ih : i≤h) (tg : t<bursts R J) (r2 : r<2)
    (pk : inside (f.row i) p) (hit : (g.tree f A post).label i x=f.node i t r p) :
    g.active A x ∧ (g.offers A).group x=block 2 t r ∧
    f.members i p ((g.offers A).spot post x) := by
  have e := (f.node_iff ih tg r2 pk ((g.offers A).home post x)).mp hit
  refine ⟨g.group_below.mp ?_,e⟩
  rw [e.1,Nat.mul_comm 2 (bursts R J)]
  exact bgrow tg r2

theorem asked (post : Bool) (ih : i≤h) (tg : t<bursts R J) (r2 : r<2)
    (pk : inside (f.row i) p) (A : Board) :
    total (n*n) (request (g.tree f A post) i (f.node i t r p))≤
      (g.region post t r W (f.members i p)).count n A := by
  rw [g.region_hit tg r2]
  apply total_mono
  intro x _
  unfold request
  split
  · rename_i e
    obtain ⟨on,same,place⟩ := g.locate f post ih tg r2 pk e
    exact Nat.le_of_eq (yes (show g.belong A post t r W (f.members i p) x from
      ⟨on,same,(g.slotL on).base.2.2.1,place⟩)).symm
  exact Nat.zero_le _

theorem reserved (post : Bool) (tg : t<bursts R J) (r2 : r<2)
    (pk : inside (f.row h) p) (A : Board) :
    total (n*n) (locked (g.tree f A post) (f.node h t r p))≤
      (g.guarded post t r p).count n A := by
  rw [guarded,g.region_hit tg r2]
  apply total_mono
  intro x _
  unfold locked
  split
  · rename_i e
    obtain ⟨on,same,place⟩ := g.locate f post (Nat.le_refl h) tg r2 pk e.2
    rw [Pieces.members,f.bottom] at place
    exact Nat.le_of_eq (yes (show g.belong A post t r (W/2) (fun q => q=p) x from
      ⟨on,same,(g.pin on).mp e.1,place⟩)).symm
  exact Nat.zero_le _

theorem spare (post : Bool) (ih : i≤h)
    (hit : (g.tree f A post).label i x=f.extent (bursts R J) i) : ¬g.active A x := by
  have eq := (f.active ih ((g.offers A).home post x) ((g.offers A).limit x)).mp hit
  exact fun h => Nat.not_lt_of_ge (Nat.le_of_eq eq.symm) (g.group_below.mpr h)

theorem unused (post : Bool) (ih : i≤h) (board : IsBoard n A) :
    overflow (g.tree f A post) i (f.extent (bursts R J) i) ≤ 2*(n*n-quota k R J W) := by
  refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ?_ (g.table.inactive_sum board))
  apply total_mono
  intro x _
  unfold request
  split
  · rename_i e
    exact Nat.le_of_eq (if_neg (g.spare f post ih e)).symm
  exact Nat.zero_le _

#print axioms asked
#print axioms reserved
end Ticket.Guide
