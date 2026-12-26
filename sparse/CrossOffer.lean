-- 由同一张普通槽表同时读取源、目标两侧的原始提议。源槽决定角色和基本轮，目标槽补齐另一轴。
import sparse.CrossSlip
namespace Ticket.Fold.Guide
open SlideCore SharedGrid Freight SharedLine Rated MultiMatch
variable {n N i j M k b R s J Q L a d r t u x y h c D : Nat} {p q : Cell}
    {U V : Cell → Prop} {A : Board}
variable (g : Guide n k b R s Q J D)

def atlas := mapOf g.z g.sq

noncomputable def left (x : Nat) := g.table.find (square n x)
noncomputable def right (A : Board) (x : Nat) := g.table.find (A (square n x))
def active (A : Board) (x : Nat) :=
  g.left x<quota k R Q ∧ g.right A x<quota k R Q
noncomputable instance (A : Board) (x : Nat) : Decidable (g.active A x) := by
  unfold active;infer_instance
noncomputable def Ls (x : Nat) := read k R (g.left x)
noncomputable def Rs (A : Board) (x : Nat) := read k R (g.right A x)
noncomputable def classAt (A : Board) (x : Nat) :=
  if g.active A x then ask g.z.setup (g.Ls x) (g.Rs A x) else 2*blocks R J
noncomputable def offset (A : Board) (x : Nat) :=
  instant R Q (g.Ls x) (g.Rs A x) - (Cut g.z).start (g.classAt A x/2)
noncomputable def protect (A : Board) (x : Nat) : Bool :=
  if g.active A x then decide (g.offset A x < (Cut g.z).width (g.classAt A x/2)/2)
  else decide (A (square n x)=corner n)

theorem slotL (ok : g.active A x) : (g.Ls x).ok k R Q := g.z.setup.read_ok ok.1
theorem slotD (ok : g.active A x) : (g.Rs A x).ok k R Q := g.z.setup.read_ok ok.2

noncomputable def offers (A : Board) : Offers (k*D) (blocks R J) where
  group := g.classAt A
  first := fun x => if g.active A x then per D (g.Ls x) (g.Ls x).role else (0,0)
  last := fun x => if g.active A x then per D (g.Rs A x) (1-(g.Ls x).role) else (0,0)
  pin := g.protect A
  limit := by
    intro x
    unfold classAt
    split
    · rename_i h;exact Nat.le_of_lt (ask_lt g.z.setup (g.slotL h) (g.slotD h))
    omega
  valid := by
    intro x
    dsimp only
    split
    · rename_i h;exact ⟨per_ok g.sq (g.slotL h) _,per_ok g.sq (g.slotD h) _⟩
    have h := Nat.mul_pos g.z.setup.rows g.atlas.pos
    have e : inside (k*D) (0,0) := ⟨h,h⟩
    exact ⟨e,e⟩

theorem group_below : (g.offers A).group x<2*blocks R J ↔ g.active A x := by
  change g.classAt A x<_ ↔ _
  unfold classAt
  split
  · rename_i h;exact iff_of_true (ask_lt g.z.setup (g.slotL h) (g.slotD h)) h
  · rename_i h;exact iff_of_false (Nat.lt_irrefl _) h

theorem short (a : g.active A x) :
    g.offset A x < (Cut g.z).width ((g.offers A).group x / 2) := by
  have e := (Cut g.z).inside (ready (g.slotL a) (g.slotD a))
  simp only [offset,offers,classAt,if_pos a,ask,bdiv (g.slotL a).2.2.2,Cuts.width]
  change instant R Q (g.Ls x) (g.Rs A x) -
    (Cut g.z).start ((Cut g.z).part (instant R Q (g.Ls x) (g.Rs A x))) < _
  unfold Cut at e ⊢
  omega

theorem omitted (e : A (square n x)=corner n) : ¬g.active A x := by
  intro h
  have u := h.2
  rw [right,e,g.table.cornered] at u
  omega

theorem origins (a : g.active A x) :
    homeAt k D (g.offers A) false (pins g.z.setup.width) b s J x =
      Rated.Mixed.flatRef k b R s (g.left x) ∧
    homeAt k D (g.offers A) true (pins g.z.setup.width) b s J x =
      Rated.Mixed.flatRef k b R s (g.right A x) := by
  dsimp only [homeAt,Offers.spot,offers,classAt]
  simp only [Bool.false_eq_true,if_false,if_true,if_pos a]
  exact both_refs g.z.setup g.sq (g.slotL a) (g.slotD a) b s

theorem valid (board : IsBoard n A) :
    Atlas.Valid (g.offers A) n b s J (pins g.z.setup.width) A (g.setup A) (g.finish A) := by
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
end Ticket.Fold.Guide


