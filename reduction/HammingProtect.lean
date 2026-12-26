-- SPDX-License-Identifier: MIT
import HammingUpper

/-! §6.3 末的三位异或保护。任意两位自由，三位的精确总代价恢复原一位。 -/
namespace PuzzleLogic
open SwitchCost

variable {P W Y V : Type} {r : Rules P W} {s m K : Nat}

def bx (p q : Bool) := p != q
def vx (p q : Bits s) : Bits s := fun i => bx (p i) (q i)
def triple (p q t : Bits s) := cat p (cat q t)
abbrev TripleSize (s : Nat) := s+(s+s)
def fstBlk (s : Nat) (w : Bits (TripleSize s)) := headPart s (s+s) w
def sndBlk (s : Nat) (w : Bits (TripleSize s)) := headPart s s (tailPart s (s+s) w)
def thdBlk (s : Nat) (w : Bits (TripleSize s)) := tailPart s s (tailPart s (s+s) w)
def parityRead (s : Nat) (w : Bits (TripleSize s)) :=
  vx (fstBlk s w) (vx (sndBlk s w) (thdBlk s w))
def padded (p : Bits s) := triple p (zeros s) (zeros s)

@[simp] theorem tripleRead (p q t : Bits s) : parityRead s (triple p q t)=vx p (vx q t) := by
  simp [parityRead,triple,fstBlk,sndBlk,thdBlk]

theorem tripleForm (w : Bits (TripleSize s)) :
    triple (fstBlk s w) (sndBlk s w) (thdBlk s w)=w := by
  simp [triple,fstBlk,sndBlk,thdBlk]

@[simp] theorem parityPadded (x : Bits s) : parityRead s (padded x)=x := by
  rw [padded,tripleRead]
  funext i
  simp [vx,bx,zeros]

@[simp] theorem padded_cost (x q : Bits s) : distance (padded x) (padded q) = distance x q := by
  simp [padded,triple,distance_cat,ham_refl]

theorem parity_near (x : Bits s) (w : Bits (TripleSize s)) :
    distance x (parityRead s w) ≤ distance (padded x) w := by
  have all (p q t : Bits s) : distance x (parityRead s (triple p q t)) ≤
      distance (padded x) (triple p q t) := by
    rw [tripleRead,padded,triple,triple,distance_cat,distance_cat]
    unfold distance count
    rw [←total_add,←total_add]
    apply mono
    intro i
    simp only [miss,zeros,vx,bx]
    cases x i <;> cases p i <;> cases q i <;> cases t i <;> decide
  simpa only [tripleForm] using all (fstBlk s w) (sndBlk s w) (thdBlk s w)

def firstPos (j : Fin s) := leftIdx (s+s) j
def secondPos (j : Fin s) := rightIdx s (leftIdx s j)
def thirdPos (j : Fin s) := rightIdx s (rightIdx s j)

theorem locate (i : Fin (TripleSize s)) :
    (∃ j : Fin s, i=firstPos j) ∨ (∃ j : Fin s, i=secondPos j) ∨
     ∃ j : Fin s, i=thirdPos j := by
  rcases parts s (s+s) i with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact .inl ⟨j,rfl⟩
  rcases parts s s j with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact .inr (.inl ⟨k,rfl⟩)
  exact .inr (.inr ⟨k,rfl⟩)

/-- 给定任何参考串及任意两个坐标，可保留这两位并把异或设成指定值。 -/
theorem two_free (x : Bits s) (w : Bits (TripleSize s))
    (i j : Fin (TripleSize s)) :
    ∃ u, parityRead s u=x ∧ u i=w i ∧ u j=w j := by
  let p := fstBlk s w
  let q := sndBlk s w
  let t := thdBlk s w
  have f : parityRead s (triple (vx x (vx q t)) q t)=x := by
    rw [tripleRead]
    funext k
    unfold vx
    cases x k <;> cases q k <;> cases t k <;> rfl
  have g : parityRead s (triple p (vx x (vx p t)) t)=x := by
    rw [tripleRead]
    funext k
    unfold vx
    cases x k <;> cases p k <;> cases t k <;> rfl
  have h : parityRead s (triple p q (vx x (vx p q)))=x := by
    rw [tripleRead]
    funext k
    unfold vx
    cases x k <;> cases p k <;> cases q k <;> rfl
  have fst (u v y : Bits s) (l : Fin s) : triple u v y (firstPos l)=u l := catL _ _ _
  have snd (u v y : Bits s) (l : Fin s) : triple u v y (secondPos l)=v l := by
    simp [triple,secondPos]
  have thd (u v y : Bits s) (l : Fin s) : triple u v y (thirdPos l)=y l := by
    simp [triple,thirdPos]
  rcases locate i with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;>
    rcases locate j with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  · exact ⟨_,g,fst _ _ _ _,fst _ _ _ _⟩
  · exact ⟨_,h,fst _ _ _ _,snd _ _ _ _⟩
  · exact ⟨_,g,fst _ _ _ _,thd _ _ _ _⟩
  · exact ⟨_,h,snd _ _ _ _,fst _ _ _ _⟩
  · exact ⟨_,f,snd _ _ _ _,snd _ _ _ _⟩
  · exact ⟨_,f,snd _ _ _ _,thd _ _ _ _⟩
  · exact ⟨_,g,thd _ _ _ _,fst _ _ _ _⟩
  · exact ⟨_,f,thd _ _ _ _,snd _ _ _ _⟩
  exact ⟨_,f,thd _ _ _ _,thd _ _ _ _⟩

def protectedRel (R : Bits s → Y → Prop) (q : Bits (TripleSize s)) (y : Y) :=
  R (parityRead s q) y

variable {R : Bits s → Y → Prop} {b : Bits (TripleSize s) → P}

theorem protect_flexible (ok : Feasible R) (i j : Fin (TripleSize s)) (a b : Bool)
    (ne : i ≠ j) :
    ∃ u y, protectedRel R u y ∧ u i=a ∧ u j=b := by
  obtain ⟨x,y,t⟩ := ok
  obtain ⟨u,e,f,g⟩ := two_free x (fun l => if l=i then a else b) i j
  exact ⟨u,y,by rw [protectedRel,e]; exact t,by simpa using f,by simpa [Ne.symm ne] using g⟩

theorem Embed.unpad (a : Embed r (protectedRel R) K b) :
    Embed r R K (fun z => b (padded z)) := by
  constructor
  · intro z q y ok
    obtain ⟨w,v,e⟩ := a.make (padded z) (padded q) y (by simpa [protectedRel] using ok)
    exact ⟨w,v,by simpa using e⟩
  intro z w v cap
  obtain ⟨q,y,h,d⟩ := a.read (padded z) w v (by unfold TripleSize; omega)
  exact ⟨parityRead s q,y,h,by have := parity_near z q; omega⟩

def Engine.unpad (a : Engine r (protectedRel R) K b) :
    Engine r R K (fun z => b (padded z)) where
  encode z q y := a.encode (padded z) (padded q) y
  decode z w :=
    let u := a.decode (padded z) w
    (parityRead s u.1,u.2)
  legal z q y ok := by
    have h := a.legal (padded z) (padded q) y (by simpa [protectedRel] using ok)
    simpa using h
  bound z w v cap := by
    obtain ⟨t,e⟩ := a.bound (padded z) w v (by unfold TripleSize; omega)
    dsimp only
    exact ⟨t,by have := parity_near z (a.decode (padded z) w).1; omega⟩

/-- 即使上游有许多额外固定开关，真正开放给候选表的仍是前 s 个。 -/
def Gates.restrict {d : Bits (s+m) → V → V} (g : Gates d) (pad : Bits m) :
    Gates (fun x : Bits s => d (cat x pad)) where
  A i := g.A (leftIdx m i)
  B i := g.B (leftIdx m i)
  C i := g.C (leftIdx m i)
  D i := g.D (leftIdx m i)
  diff i := g.diff _
  ab i := g.ab _
  bc i := g.bc _
  ac i := g.ac _
  a z i := by rw [g.a,catL]
  b' z i := by rw [g.b',catL]
  c z i := by rw [g.c,catL]
  d z i := g.d _ _
  static p away z w := by
    by_cases inside : ∃ i, p=g.A i ∨ p=g.B i ∨ p=g.C i
    · obtain ⟨i,e⟩ := inside
      rcases parts s m i with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · obtain ⟨x,y,t⟩ := away j
        exact False.elim (e.elim x (fun h => h.elim y t))
      rcases e with rfl | rfl | rfl <;> simp [g.a,g.b',g.c]
    apply g.static
    intro i
    exact ⟨fun e => inside ⟨i,.inl e⟩,fun e => inside ⟨i,.inr (.inl e)⟩,
      fun e => inside ⟨i,.inr (.inr e)⟩⟩

def Gates.unpad {d : Bits (TripleSize s) → V → V} (g : Gates d) :
    Gates (fun x => d (padded x)) := g.restrict (cat (zeros s) (zeros s))

#print axioms parity_near
#print axioms protect_flexible
#print axioms Embed.unpad
#print axioms Engine.unpad
#print axioms Gates.unpad
end PuzzleLogic
