-- 所有时段取相同规模。横线的时段、块、件三层全部反读，保留严格跨箱件数。
import sparse.MeshCounts
namespace Rated
open SlideCore SharedGrid RatedLine TimedDrain
open Trip.Packing
open SharedLine (total total_change total_reverse)
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap w : Nat}
    {E : Nat → Leg} {f : Trip k R N P} {stamp : Dest}

structure Orders (f : Trip k R N P) (J w c cap : Nat) : Prop where
  size : N=P*(J*w)
  ticks : ∀ t, t<P → ∀ j, t*(J*w)≤j → j<(t+1)*(J*w) → f.time j=t
  left : ∀ t, t<P → Loads (fun i => (f.arc i).row (f.seq (f.time i))) k (t*(J*w)) J w c cap
  right : ∀ t, t<P → Loads f.legV k (t*(J*w)) J w c cap

theorem reverse_block (tP : t<P) (w : Nat) :
    t*w+(rev P t+1)*w=P*w ∧ (t+1)*w+rev P t*w=P*w := by
  rw [←Nat.add_mul,←Nat.add_mul,show t+(rev P t+1)=P by unfold rev;omega,
    show t+1+rev P t=P by unfold rev;omega]
  exact ⟨rfl,rfl⟩

theorem reverse_span (h : a+b+w=N) (g : Dest) :
    span a w (fun i => g (rev N i)) = span b w g := by
  refine Eq.trans (total_change _ ?_) (total_reverse w (fun j => g (b+j)))
  intro i hi
  dsimp only [rev]
  rw [show N-1-(a+i)=b+(w-1-i) by omega]

theorem flipped (h : a+b+J*w=N) (z : Loads E k b J w c cap) :
    Loads (fun i => E (rev N i)) k a J w c cap := by
  have eq (t) (ht : t<J) : a+t*w+(b+rev J t*w)+w=N := by
    have e := (reverse_block ht w).2
    rw [Nat.succ_mul] at e
    omega
  constructor
  · intro t ht r u i j hr hu hi hj neq
    have price := reverse_span (eq _ ht) (loading E r u i j)
    exact Nat.le_trans (z.enough (rev J t) (rev_lt ht) r u i j hr hu hi hj neq) (Nat.le_of_eq price.symm)
  intro t ht r u j hr hu hj
  exact Nat.le_trans (Nat.le_of_eq (reverse_span (eq _ ht) (ending E r u j)))
    (z.limit _ (rev_lt ht) r u j hr hu hj)

def makePost (S : Rate) (u : FitsWidth k d R s) (db : d≤b)
    (o : ∀ j, j<N → (E j).on k R) (z : Sizes b h H J c k)
    (size : N=P*(J*w)) (g : Nat → Pattern R)
    (st : ∀ t, t<P → ∀ j, t*(J*w)≤j → j<(t+1)*(J*w) → stamp j=t)
    (p : ∀ t, t<P → ∀ j, t*(J*w)≤j → j<(t+1)*(J*w) → (g t).fits (E j))
    (cnt : ∀ t, t<P → Loads E k (t*(J*w)) J w c cap) :
    Posting (depart E k d s) (arriveAt E k d s) stamp S N (4*k) (k*d) k b h H J c cap P where
  opens := fun t => t*(J*w)
  width := fun _ => w
  geometry := fun t => (g t).grid u db
  sizes := z
  ok := leg_fleets u o
  start := Nat.zero_mul _
  endT := size.symm
  step := fun _ _ => Nat.succ_mul _ _
  phase := fun t tp j lo hi => st t tp j lo (by rw [Nat.succ_mul];exact hi)
  supplies := by
    intro t tp
    have h := Nat.mul_le_mul_right (J*w) tp
    rw [Nat.succ_mul] at h
    exact load_grid u db o (by dsimp only;omega) (fun _ a b => p t tp _ a (by rw [Nat.succ_mul];exact b)) (cnt t tp)

theorem Orders.mirror (z : Orders f J w c cap) (tp : t<P)
    (lo : t*(J*w)≤j) (hi : j<(t+1)*(J*w)) : f.time (rev N j)=rev P t := by
  have a := reverse_block tp (J*w)
  unfold rev at a
  have high := Nat.mul_le_mul_right (J*w) (show t+1≤P from tp)
  have := z.size
  exact z.ticks _ (rev_lt tp) _ (by unfold rev;omega) (by unfold rev;omega)

def Orders.first (q : Mesh k b R s) (z : Orders f J w c cap) (p : Sizes b h H J c k) :
    FirstPost f b s h H J c cap := by
  intro S
  apply makePost (stamp:=f.reflect) (E:=f.legH) S q.wide (Nat.le_refl _)
    (fun _ h => CargoArc.horizontal (f.valid _ (rev_lt h)) _) p z.size
    (fun t => hPattern (f.seq (rev P t)))
  · intro t tp j lo hi
    rw [Trip.reflect,z.mirror tp lo hi,rev_pair tp]
  · intro t tp j lo hi
    rw [Trip.legH,z.mirror tp lo hi]
    exact ⟨rfl,rfl⟩
  intro t tp
  have e := (reverse_block tp (J*w)).1
  rw [Nat.succ_mul] at e
  have := z.size
  exact flipped (by omega : t*(J*w)+rev P t*(J*w)+J*w=N) (z.left _ (rev_lt tp))

def Orders.second (q : Mesh k b R s) (z : Orders f J w c cap) (p : Sizes b h H J c k) :
    SecondPost f b s h H J c cap := by
  intro S
  apply makePost (stamp:=f.time) (E:=f.legV) S q.narrow (Nat.sub_le _ _)
    (fun _ h => CargoArc.vertical (f.valid _ h) _) p z.size
    (fun t => vPattern (f.seq t)) z.ticks _ z.right
  intro t tp j lo hi
  rw [Trip.legV,z.ticks _ tp _ lo hi]
  exact ⟨rfl,rfl⟩

#print axioms Orders.first
#print axioms Orders.second
end Rated
