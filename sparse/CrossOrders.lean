-- 反序演练同时逆转小段和段内次序。小段长度可以不相等。
import sparse.CrossLoads
namespace Rated.Mixed
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap w : Nat}
    {e : Leg} {g : Pattern R} {E : Nat → Leg} {f : Arc} {tick : Dest}

open Trip.Packing

def backwards (tick : Dest) (N L t : Nat) := N-tick (L-t)

theorem reversed_asc (asc : Cross.Asc tick) (N l : Nat) :
    Cross.Asc (backwards tick N l) := by
  intro i j ij
  unfold backwards
  have := asc _ _ (show l-j≤l-i by omega)
  omega

theorem reversed_batch (asc : Cross.Asc tick) (last : tick l=N) (hi : i<l)
    (z : Loads E k (tick (rev l i)) (tick (rev l i+1)-tick (rev l i)) c cap) :
    let f := backwards tick N l
    Loads (fun x => E (rev N x)) k (f i) (f (i+1)-f i) c cap := by
  intro f
  have a := asc _ _ (show rev l i≤rev l i+1 by omega)
  have b := asc _ _ (show rev l i+1≤l by unfold rev;omega)
  rw [last] at b
  have t : f i=N-tick (rev l i+1) := by
    dsimp only [f,backwards]
    rw [show l-i=rev l i+1 by unfold rev;omega]
  have u : f (i+1)=N-tick (rev l i) := by
    dsimp only [f,backwards]
    rw [show l-(i+1)=rev l i by unfold rev;omega]
  have eq : f (i+1)-f i=tick (rev l i+1)-tick (rev l i) := by omega
  rw [eq]
  have date : f i+tick (rev l i)+(tick (rev l i+1)-tick (rev l i))=N := by omega
  constructor
  · intro x y a b xk y2 ak bk diff
    exact Nat.le_trans (z.enough _ _ _ _ xk y2 ak bk diff)
      (Nat.le_of_eq (reverse_span date (loading E x y a b)).symm)
  intro x y j xk y2 jk
  exact Nat.le_trans (Nat.le_of_eq (reverse_span date (ending E x y j))) (z.limit _ _ _ xk y2 jk)

structure Orders (f : Trip k R N P) (tick : Dest) (J c cap : Nat) : Prop where
  asc : Cross.Asc tick
  zero : tick 0=0
  last : tick (P*J)=N
  phase : ∀ t, t<P → ∀ j,tick (t*J)≤j → j<tick ((t+1)*J) → f.time j=t
  left : ∀ t, t<P*J →
    Loads (fun j => (f.arc j).initial (f.seq (f.time j)) k) k (tick t) (tick (t+1)-tick t) c cap
  right : ∀ t, t<P*J → Loads f.legV k (tick t) (tick (t+1)-tick t) c cap

variable {trip : Trip k R N P}
theorem Orders.mirror (z : Orders trip tick J c cap) (tp : t<P)
    (lo : backwards tick N (P*J) (t*J)≤j)
    (hi : j<backwards tick N (P*J) ((t+1)*J)) :
    trip.reflect j=t := by
  have a := reverse_block tp J
  rw [backwards,show P*J-t*J=(rev P t+1)*J by rw [←a.1,Nat.add_sub_cancel_left]] at lo
  rw [backwards,show P*J-(t+1)*J=rev P t*J by rw [←a.2,Nat.add_sub_cancel_left]] at hi
  rw [Trip.reflect,z.phase _ (rev_lt tp) _ (by unfold rev at *;omega)
    (by unfold rev at *;omega),rev_pair tp]

def Orders.first (z : Orders trip tick J c cap) (q : Mesh k b R s)
    (size : Cross.Sizes k (thinSize k b) b h H J c) : FirstPost trip b s h H J c cap := by
  let f := backwards tick N (P*J)
  have start : f 0=0 := by simp only [f,backwards,Nat.sub_zero,z.last,Nat.sub_self]
  have stop : f (P*J)=N := by simp only [f,backwards,Nat.sub_self,z.zero,Nat.sub_zero]
  have asc := reversed_asc z.asc N (P*J)
  refine ⟨f,(flat q.residues).grid q.narrow (Nat.sub_le _ _),size,q.rows,trip.horiz q,
    asc,start,stop,fun _ e _ lo hi => z.mirror e lo hi,?_⟩
  exact load_grid q.narrow (Nat.sub_le _ _)
    (E:=trip.legH) (fun _ hj => Arc.initial_ok (trip.valid _ (rev_lt hj)) _)
    (fun _ _ => initial_flat _ _ _) asc stop
    (fun _ ht => reversed_batch z.asc z.last ht (z.left _ (rev_lt ht)))

def Orders.second (z : Orders trip tick J c cap) (q : Mesh k b R s)
    (size : Cross.Sizes k (thinSize k b) b h H J c) : SecondPost trip b s h H J c cap :=
  ⟨tick,(flat q.residues).grid q.narrow (Nat.sub_le _ _),size,q.rows,trip.vert q,
    z.asc,z.zero,z.last,z.phase,load_grid q.narrow (Nat.sub_le _ _)
      (E:=trip.legV) (fun _ hj => Arc.final_ok (trip.valid _ hj) _)
      (fun _ _ => final_flat _ _ _) z.asc z.last z.right⟩

#print axioms Orders.first
#print axioms Orders.second
end Rated.Mixed

