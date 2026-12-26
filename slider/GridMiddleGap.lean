-- SPDX-License-Identifier: MIT
import GridMiddleGeometry

/-!
两步还是四步的间隙。四个自由位已经足以把任意公式可满足性写成
两张已知低费用盘之间的编辑距离判定，且低费用图连通、直径为四。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat} {u v : Code q d}

theorem two_steps {o : Offer} {L : Nat} {A B : Board o.n} (p : Edits o L A B 2) :
    ∃ C, Edits o L A C 1 ∧ Nearby C B := by
  cases p with
  | next old edge _ _ => exact ⟨_,old,edge⟩

theorem midpoint (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d)
    (diff : distance u v=2) (p : CheapEdits f hd u v 2) :
    ∃ w, distance u w=1 ∧ distance w v=1 ∧ ¬Failed f hd w := by
  obtain ⟨_,old,edge⟩ := two_steps p
  obtain ⟨w,b⟩ := (output f hd).2.2.onto _ old.track.end_ok.1
  have upper : distance u w≤1 := lower f hd old u w rfl b
  rw [←b] at edge
  have near := (adjacent f hd w v).mp edge
  have tri := Valley.triangle u w v
  refine ⟨w,by omega,near,?_⟩
  intro fail
  have low := old.track.end_ok.2
  rw [←b] at low
  have no := ((price f hq hd w).2.mpr fail).threshold.mp low
  omega

namespace Four
open Small (once)

def lift (g : Form (Fin r)) : Statement 2 (Fin r) := g.rename Sum.inr
def startWord : Code 2 1 := fun i => decide (i.val=3)
def endWord : Code 2 1 := fun i => decide (i.val≠1)

theorem source (g : Form (Fin r)) (x : Bits 2) (y : Bits r) :
    Holds (lift g) x y ↔ Form.eval y g=true := by
  rw [Holds,lift,Form.rename_eval]
  rfl

theorem gap : distance startWord endWord=2 := by decide
theorem left_level : distance startWord (zeros _)=1 := by decide
theorem right_level : distance endWord (zeros _)=3 := by decide

theorem start_low : ¬Matched once startWord :=
  fun m => (show flag once startWord≠true by decide) ((flag_iff once _).mpr m)

theorem end_low : ¬Matched once endWord :=
  fun m => (show flag once endWord≠true by decide) ((flag_iff once _).mpr m)

theorem test_middle (w : Code 2 1) (a : distance startWord w=1) (b : distance w endWord=1) :
    Matched once w := by
  have ne : startWord≠w := fun e => by rw [e,ham_refl] at a; omega
  obtain ⟨i,d⟩ := differing ne
  have z := closer i d
  have eq : flipBit i startWord=w := ham_zero.mp (by omega)
  rw [←eq] at b ⊢
  apply (flag_iff once _).mp
  have h : i.val<4 := i.isLt
  have split : i=⟨0,by decide⟩ ∨ i=⟨1,by decide⟩ ∨ i=⟨2,by decide⟩ ∨ i=⟨3,by decide⟩ := by
    have vals : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 := by omega
    rcases vals with e|e|e|e
    · exact .inl (Fin.ext e)
    · exact .inr (.inl (Fin.ext e))
    · exact .inr (.inr (.inl (Fin.ext e)))
    exact .inr (.inr (.inr (Fin.ext e)))
  rcases split with rfl|rfl|rfl|rfl
  · decide
  · exact ((show distance (flipBit ⟨1,by decide⟩ startWord) endWord≠1 by decide) b).elim
  · decide
  exact ((show distance (flipBit ⟨3,by decide⟩ startWord) endWord≠1 by decide) b).elim

def SAT (g : Form (Fin r)) := ∃ y, Form.eval y g=true

theorem costs_two (g : Form (Fin r)) :
    CheapEdits (lift g) once startWord endWord 2 ↔ SAT g := by
  constructor
  · intro e
    obtain ⟨w,a,b,safe⟩ := midpoint (lift g) (by decide) once gap e
    apply Classical.byContradiction
    intro unsat
    refine safe ⟨test_middle w a b,?_⟩
    rintro ⟨y,ok⟩
    exact unsat ⟨y,(source g _ y).mp ok⟩
  rintro ⟨y,ok⟩
  have all (w : Code 2 1) : ¬Failed (lift g) once w :=
    fun z => z.2 ⟨y,(source g _ y).mpr ok⟩
  let t := flipBit ⟨0,by decide⟩ startWord
  have stepA : distance startWord t=1 := flip_cost _ _
  have stepB : distance t endWord=1 := by change distance (flipBit ⟨0,by decide⟩ startWord) endWord=1; decide
  have start := begin_at (lift g) (by decide) once (all startWord)
  have mid := continue_to (lift g) (by decide) once start stepA (all t)
  exact continue_to (lift g) (by decide) once mid stepB (all endWord)

def Length (g : Form (Fin r)) (k : Nat) :=
  CheapEdits (lift g) once startWord endWord k ∧
  ∀ j, CheapEdits (lift g) once startWord endWord j → k≤j

theorem shortest (g : Form (Fin r)) :
    (Length g 2 ↔ SAT g) ∧ (Length g 4 ↔ ¬SAT g) := by
  have two : Length g 2 ↔ SAT g := by
    rw [←costs_two]
    refine ⟨And.left,fun p => ⟨p,?_⟩⟩
    intro j e
    have bound := lower (lift g) once e _ _ rfl rfl
    rw [gap] at bound
    exact bound
  refine ⟨two,?_,?_⟩
  · intro high ok
    have := high.2 _ (two.mpr ok).1
    omega
  intro fail
  obtain ⟨k,p,m,spec⟩ := exact_path (lift g) (by decide) once (by decide)
    (u:=startWord) (v:=endWord) (fun h => start_low h.1) (fun h => end_low h.1)
  have ne : k≠2 := fun e => fail (two.mp (e ▸ (show Length g k from ⟨p,m⟩)))
  have eq : k=4 := by rw [gap] at spec; omega
  exact eq ▸ (show Length g k from ⟨p,m⟩)

#print axioms midpoint
#print axioms test_middle
#print axioms costs_two
#print axioms shortest

end Four
end Grid.Duo.Middle
