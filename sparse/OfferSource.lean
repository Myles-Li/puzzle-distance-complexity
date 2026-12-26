-- 把初盘每个标签反查到两端参考票，形成完全确定的原始提议表。
import sparse.OfferGroup
namespace Ticket.Guide
open SlideCore SharedGrid Freight SharedLine Rated
variable {n N i j M k b R s J W a d r t u x y : Nat} {p q : Stub} {A : Board}
variable (g : Guide n k b R s J W)

noncomputable def left (x : Nat) := g.table.find (square n x)
noncomputable def right (A : Board) (x : Nat) := g.table.find (A (square n x))
def active (A : Board) (x : Nat) :=
  g.left x<quota k R J W ∧ g.right A x<quota k R J W
noncomputable instance (A : Board) (x : Nat) : Decidable (g.active A x) := by
  unfold active;infer_instance
noncomputable def L (x : Nat) := decode k W (g.left x)
noncomputable def D (A : Board) (x : Nat) := decode k W (g.right A x)
noncomputable def classAt (A : Board) (x : Nat) :=
  if g.active A x then (g.L x).request (g.D A x) R J else 2*bursts R J
noncomputable def protect (A : Board) (x : Nat) : Bool :=
  if g.active A x then decide ((g.L x).serial<W/2) else decide (A (square n x)=corner n)

theorem slotL (ok : g.active A x) : SlotData (g.L x) k R J W := g.z.setup.data ok.1
theorem slotD (ok : g.active A x) : SlotData (g.D A x) k R J W := g.z.setup.data ok.2

noncomputable def offers (A : Board) : Offers k (bursts R J) where
  group := g.classAt A
  first := fun x => if g.active A x then (g.L x).cell else (0,0)
  last := fun x => if g.active A x then (g.D A x).cell else (0,0)
  pin := g.protect A
  limit := by
    intro x
    unfold classAt
    split
    · rename_i h;exact Nat.le_of_lt (request_lt (g.slotL h) _)
    omega
  valid := by
    intro x
    dsimp only
    split
    · rename_i h;exact ⟨(g.slotL h).base.2.2.2,(g.slotD h).base.2.2.2⟩
    have e : inside k (0,0) := ⟨g.z.setup.columns,g.z.setup.columns⟩
    exact ⟨e,e⟩

theorem group_below : (g.offers A).group x<2*bursts R J ↔ g.active A x := by
  change g.classAt A x<_ ↔ _
  unfold classAt
  split
  · rename_i h;exact iff_of_true (request_lt (g.slotL h) _) h
  · rename_i h;exact iff_of_false (Nat.lt_irrefl _) h

theorem omitted (e : A (square n x)=corner n) : ¬g.active A x := by
  intro h
  have u := h.2
  rw [right,e,g.table.cornered] at u
  omega

theorem origins (a : g.active A x) :
    (g.offers A).homeAt false (period g.z.setup.width) b s J x =
      front k W J b s (period g.z.setup.width) (g.left x) ∧
    (g.offers A).homeAt true (period g.z.setup.width) b s J x =
      front k W J b s (period g.z.setup.width) (g.right A x) := by
  dsimp only [Offers.homeAt,Offers.spot,offers,classAt]
  simp only [Bool.false_eq_true,if_false,if_true,if_pos a]
  exact ⟨reference_left (g.slotL a) _ _ _,reference_right (g.slotL a) _ _ _⟩

theorem valid (board : IsBoard n A) :
    (g.offers A).Valid n b s J (period g.z.setup.width) A (g.setup A) (g.finish A) := by
  refine ⟨fun _ h => board.valid _ (square_inside h),?_,?_,?_⟩
  · intro x _ e
    have off := g.omitted e
    simp [offers,classAt,protect,off,e]
  · intro x _ idle
    have out := fun e => Nat.not_lt_of_ge idle (g.group_below.mpr e)
    have miss : g.table.inactive A (square n x)=1 := if_neg out
    rw [setup,finish,miss,Nat.mul_one]
    exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩
  intro x _ real
  have on := g.group_below.mp real
  obtain ⟨left,right⟩ := g.origins on
  rw [left,right]
  exact ⟨Nat.le_trans (g.grant_pays on.1) (Nat.le_add_right _ _),
    Nat.le_trans (g.grant_pays on.2) (Nat.le_add_right _ _)⟩

#print axioms valid
end Ticket.Guide
