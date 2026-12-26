-- SPDX-License-Identifier: MIT
-- 从格点集合的连通性归纳生成微块拼圈的几何树。
-- 可以有一个已造好的独立端头作为种子。因而两条折返臂无需先在外部相连。
import MacroPath

namespace Upper.Lattice
open TileCharge Units Pipe Side

abbrev Set := Cell → Prop
def east (p : Cell) := (p.1+4,p.2)
def south (p : Cell) := (p.1,p.2+4)
def west (p : Cell) := (p.1-4,p.2)
def north (p : Cell) := (p.1,p.2-4)

def step (p : Cell) : Side → Cell
  | .east => east p
  | .south => south p
  | .west => west p
  | .north => north p

theorem back (p : Cell) (d : Side) : step (step p d) d.opp = p := by
  cases d <;> simp [step,opp,east,west,south,north] <;> omega

theorem touches (p : Cell) (d : Side) : Side.Fits p (step p d) d := by
  cases d <;> simp [Side.Fits,step,east,west,south,north] <;> omega

def Aligned (p : Cell) := p.1 % 4 = 0 ∧ p.2 % 4 = 0

theorem collision {p q i : Cell} (a : Aligned p) (b : Aligned q) (x : Big p i) (y : Big q i) :
    p = q := by
  unfold Aligned at *
  unfold Big at *
  apply Prod.ext <;> omega

def Foot (s : Set) (i : Cell) := ∃ p, s p ∧ Big p i

def Grows (s : Set) (ports : Cell → Side → Prop) :=
  ∀ P : Set,
    (∀ p d, ports p d → P (step p d)) →
    (∀ p, s p → P p → ∀ d, s (step p d) → P (step p d)) →
    ∀ p, s p → P p

-- 足够条件只作用于一套尚未占用的大格位置和种子可用面的名单。
def Away (seed : Mosaic) (s : Set) := ∀ i, seed.Occ i → ¬ Foot s i

structure Source (s : Set) (seed : Mosaic) (ports : Cell → Side → Prop) : Prop where
  legal : seed.Legal
  outlet : ∀ p d, ports p d → seed.Free p d ∧ s (step p d)
  separate : Away seed s
  solid : ∀ p d, ports p d → ∀ i, Big p i → seed.Occ i

-- 扩张过程中已有的大格为 y；未处理格属于 s，未要求精确的数量或无重复的枚举。
structure Build (seed : Mosaic) (ports : Cell → Side → Prop) (s y : Set) (a : Mosaic) : Prop where
  sub : ∀ p, y p → s p
  legal : a.Legal
  points : ∀ i, a.Occ i ↔ seed.Occ i ∨ Foot y i
  keep : ∀ p d, seed.Free p d → ¬ s p → ¬ ports p d → a.Free p d
  waiting : ∀ p d, ports p d → ¬ y (step p d) → a.Free p d
  faces : ∀ p, y p → ∀ d, ¬ y (step p d) → s (step p d) ∨ ¬ seed.Occ (portNeighbor p d) → a.Free p d

variable {seed a : Mosaic} {s y : Set} {ports : Cell → Side → Prop} {p q : Cell} {d : Side}

theorem first (h : Source s seed ports) :
    Build seed ports s (fun _ => False) seed := by
  exact ⟨fun _ f => f.elim,h.legal,fun i => by simp [Foot],fun _ _ f _ _ => f,
    fun p d hp _ => (h.outlet p d hp).1,fun _ f => f.elim⟩

theorem Source.no_fake (h : Source s seed ports) (hp : ports p d) : ¬ s p := by
  intro mem
  have point : Big p p := by unfold Big; omega
  exact h.separate _ (h.solid p d hp _ point) ⟨p,mem,point⟩

theorem other {x y : Cell} {i j : Side} (f : step x i ≠ step y j) :
    x ≠ y ∨ i ≠ j := by
  by_cases h : x = y
  · subst y
    exact .inr (fun e => f (by rw [e]))
  exact .inl h

theorem bump (src : Source s seed ports) (grid : ∀ r, s r → Aligned r)
    (h : Build seed ports s y a) (fromOld : ports p d ∨ y p)
    (avail : s (step p d)) (fresh : ¬ y (step p d)) :
    Build seed ports s (fun x => y x ∨ x = step p d) (.glue a (.grid (step p d)) p (step p d) d) := by
  have openSide : a.Free p d := fromOld.elim
    (fun hp => h.waiting _ _ hp fresh) (fun hp => h.faces _ hp _ fresh (.inl avail))
  have clear : ∀ i, a.Occ i → ¬ (Mosaic.grid (step p d)).Occ i := by
    intro i hi hi'
    have mem := (Mosaic.grid_occ _ _).mp hi'
    rcases (h.points i).mp hi with g | ⟨q,old,hit⟩
    · exact src.separate _ g ⟨_,avail,mem⟩
    · have eq := collision (grid _ (h.sub _ old)) (grid _ avail) hit mem
      exact fresh (eq ▸ old)
  refine ⟨?_,⟨h.legal,trivial,openSide,Mosaic.grid_free _ _,touches _ _,clear⟩,?_,?_,?_,?_⟩
  · rintro x (hx|rfl)
    · exact h.sub _ hx
    · exact avail
  · intro i
    rw [Mosaic.Occ,Mosaic.grid_occ,h.points]
    constructor
    · rintro ((g|⟨q,hq,b⟩)|b)
      · exact .inl g
      · exact .inr ⟨q,Or.inl hq,b⟩
      · exact .inr ⟨_,Or.inr rfl,b⟩
    · rintro (g|⟨q,(hq|eq),b⟩)
      · exact .inl (.inl g)
      · exact .inl (.inr ⟨q,hq,b⟩)
      · subst q
        exact .inr b
  · intro x f was outside notUsed
    refine Or.inl ⟨h.keep _ _ was outside notUsed,?_⟩
    by_cases eq : x = p
    · subst x
      apply Or.inr
      intro eq
      subst f
      exact fromOld.elim notUsed (fun hp => outside (h.sub _ hp))
    · exact .inl eq
  · intro x f hold no
    exact Or.inl ⟨h.waiting _ _ hold (fun old => no (.inl old)),other (fun e => no (.inr e))⟩
  · intro x hx f empty exposed
    cases hx with
    | inl mem =>
      exact Or.inl ⟨h.faces _ mem _ (fun old => empty (.inl old)) exposed,
                    other (fun e => empty (.inr e))⟩
    | inr eq =>
      subst x
      refine Or.inr ⟨Mosaic.grid_free _ _,.inr ?_⟩
      intro eq
      subst f
      rw [back] at empty exposed
      rcases fromOld with hp | hp
      · exact exposed.elim (src.no_fake hp)
          (fun n => n (src.solid p d hp _ (Side.faces (touches p d)).2))
      · exact empty (.inl hp)

theorem pop {x : Cell} {t : List Cell} (h : x ∈ t) :
    ∃ r : List Cell, t.length = r.length+1 ∧ ∀ i ∈ t, i = x ∨ i ∈ r := by
  induction t with
  | nil => simp at h
  | cons u t ih =>
    rcases List.mem_cons.mp h with eq|mem
    · subst u
      exact ⟨t,rfl,fun _ h => List.mem_cons.mp h⟩
    obtain ⟨r,count,sub⟩ := ih mem
    refine ⟨u::r,by simp [count],?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inr (by simp)
    exact (sub _ h).imp_right (fun k => List.mem_cons.mpr (.inr k))

theorem expand (src : Source s seed ports) (grid : ∀ r, s r → Aligned r) (g : Grows s ports)
    (k : Nat) {t : List Cell} (size : t.length ≤ k) (h : Build seed ports s y a)
    (cover : ∀ i, s i → y i ∨ i ∈ t) : ∃ u, Build seed ports s s u := by
  induction k generalizing a y t with
  | zero =>
    have eq : y = s := by
      funext p
      apply propext
      exact ⟨h.sub _,fun hp => (cover p hp).resolve_right
        (by cases t <;> simp at size ⊢)⟩
    subst y
    exact ⟨a,h⟩
  | succ n ih =>
    by_cases done : ∀ i, s i → y i
    · have eq : y = s := funext (fun p => propext ⟨h.sub _,done _⟩)
      subst y
      exact ⟨a,h⟩
    have advance : ∃ p d, (ports p d ∨ y p) ∧ s (step p d) ∧ ¬ y (step p d) := by
      apply Classical.byContradiction
      intro blocked
      apply done
      exact g y (fun p d hp => Classical.byContradiction
          (fun no => blocked ⟨p,d,.inl hp,(src.outlet _ _ hp).2,no⟩))
        (fun p _ yp d mem => Classical.byContradiction
          (fun no => blocked ⟨p,d,.inr yp,mem,no⟩))
    obtain ⟨p,d,old,mem,new⟩ := advance
    obtain ⟨r,sz,sub⟩ := pop ((cover _ mem).resolve_left new)
    have next := bump src grid h old mem new
    refine ih (t := r) (by omega) next ?_
    intro x hx
    rcases cover x hx with u|u
    · exact .inl (.inl u)
    rcases sub _ u with eq|hit
    · exact .inl (.inr eq)
    · exact .inr hit

def Bounded (s : Set) := ∃ t : List Cell, ∀ p, s p → p ∈ t

theorem generate (src : Source s seed ports) (grid : ∀ r, s r → Aligned r)
    (g : Grows s ports) (bound : Bounded s) : ∃ u, Build seed ports s s u := by
  obtain ⟨t,cover⟩ := bound
  exact expand src grid g t.length (Nat.le_refl _) (first src) (fun i hi => .inr (cover i hi))

#print axioms bump
#print axioms generate

def Connected (s : Set) :=
  ∀ P : Set, (∃ i, s i ∧ P i) →
    (∀ p, s p → P p → ∀ d, s (step p d) → P (step p d)) → ∀ i, s i → P i

def Built (s : Set) (a : Mosaic) :=
  a.Legal ∧ (∀ i, a.Occ i ↔ Foot s i) ∧
    ∀ p, s p → ∀ d, ¬ s (step p d) → a.Free p d

theorem unseeded (grid : ∀ r, s r → Aligned r) (g : Connected s) (bound : Bounded s)
    (init : s p) : ∃ a, Built s a := by
  let y := fun q => s q ∧ q ≠ p
  let outlets := fun q d => q = p ∧ y (step q d)
  have src : Source y (.grid p) outlets := by
    refine ⟨trivial,?_,?_,?_⟩
    · rintro q d ⟨rfl,h⟩
      exact ⟨Mosaic.grid_free _ _,h⟩
    · rintro i hi ⟨q,hq,b⟩
      exact hq.2 (collision (grid _ hq.1) (grid _ init) b ((Mosaic.grid_occ _ _).mp hi))
    · rintro q d ⟨rfl,_⟩ i hi
      exact (Mosaic.grid_occ _ _).mpr hi
  have growth : Grows y outlets := by
    intro P openP expandP x hx
    have all := g (fun i => i = p ∨ P i) ⟨_,init,Or.inl rfl⟩
    have enter : ∀ a, s a → a = p ∨ P a → ∀ d, s (step a d) → step a d = p ∨ P (step a d) := by
      intro a ha reached d mem
      by_cases eq : step a d = p
      · exact .inl eq
      by_cases here : a = p
      · exact .inr (openP a d ⟨here,mem,eq⟩)
      exact .inr (expandP _ ⟨ha,here⟩ (reached.resolve_left here) _ ⟨mem,eq⟩)
    exact (all enter x hx.1).resolve_left hx.2
  have bounded : Bounded y := by
    obtain ⟨b,h⟩ := bound
    exact ⟨b,fun q hq => h _ hq.1⟩
  obtain ⟨a,h⟩ := generate src (fun i hi => grid i hi.1) growth bounded
  refine ⟨a,h.legal,?_,?_⟩
  · intro i
    rw [h.points,Mosaic.grid_occ]
    constructor
    · rintro (b|⟨q,hq,b⟩)
      · exact ⟨p,init,b⟩
      · exact ⟨q,hq.1,b⟩
    · rintro ⟨q,hq,b⟩
      by_cases eq : q = p
      · subst q
        exact .inl b
      · exact .inr ⟨q,⟨hq,eq⟩,b⟩
  · intro q hq d notIn
    by_cases eq : q = p
    · subst q
      exact h.keep _ _ (Mosaic.grid_free _ _) (fun u => u.2 rfl) (fun u => notIn u.2.1)
    refine h.faces q ⟨hq,eq⟩ d (fun u => notIn u.1) (.inr ?_)
    intro full
    have x := (Mosaic.grid_occ _ _).mp full
    have ok : Aligned (step q d) := by
      have a := grid _ hq
      cases d <;> simp [step,east,west,north,south,Aligned] at * <;> omega
    have same := collision ok (grid _ init) (Side.faces (touches q d)).1 x
    exact notIn (same.symm ▸ init)

#print axioms unseeded
end Upper.Lattice
