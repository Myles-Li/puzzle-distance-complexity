-- SPDX-License-Identifier: MIT
import GeoShell
import GeoLine

/-! 按最低行带包住上方已完成的所有带。共用行的第一列留给新带。
    其余列留给上方的来回路，包括顶行从第一列走到第三列的特例。 -/
namespace Geo
namespace Nest
open Classical
variable {a h : Int} {n q k : Nat} {f g r s t : Flow}

def edge (k : Nat) : Int := 1+8*(k:Int)
def axis (k : Nat) : Int := 3+8*(k:Int)

def high (h : Int) (v : XY) := h<v.1 ∨ h=v.1 ∧ v.2=1

def Above (h : Int) (f : Flow) := ∀ v, h≤v.1 → f v=⟨v,0⟩
def Sealed (h : Int) (f : Flow) :=
  (∀ v, high h v → f v=⟨v,0⟩) ∧ (∀ v, v.1≤h → (f v).pos.1≤h)

def Metric (f : Flow) := ∀ v, (f v).cost=md v (f v).pos

noncomputable def nested (a : Int) (r s : Flow) : Flow := fun v =>
  if high (a-2) v then r v else s v

theorem idle_before {v : XY} (e : f v=⟨v,0⟩) : compose f g v=g v := by simp [compose,e]

theorem idle_after {v : XY} (e : g (f v).pos=⟨(f v).pos,0⟩) :
    compose f g v=f v := by simp [compose,e]

theorem unchanged (ff : Upward a f) (v : XY) (low : ¬high (a-2) v) :
    f v=⟨v,0⟩ := by
  rcases ff v with l|l
  · exact l
  unfold high at low
  exfalso
  omega

theorem outer_advance (ff : Upward a f) (v : XY) (lo : high (a-2) v) :
    high (a-2) (f v).pos := by
  rcases ff v with l|l
  · rw [l]
    exact lo
  exact Or.inl l.2.2.2.1

theorem shell_bound (ff : Upward a f) (gg : Downward a g) :
    Sealed (a+6) (compose f g) := by
  constructor
  · intro v top
    unfold high at top
    have e : f v=⟨v,0⟩ := by rcases ff v with l|l; exact l; exfalso; omega
    rw [idle_before e]
    rcases gg v with l|l
    · exact l
    exfalso
    omega
  intro v le
  have row : (f v).pos.1≤a+6 := by
    rcases ff v with l|l
    · rw [l]
      exact le
    omega
  change (g (f v).pos).pos.1≤a+6
  rcases gg (f v).pos with l|l
  · rw [l]
    exact row
  omega

theorem nested_bound (inner : Sealed (a-2) s) (outer : Sealed (a+6) r) :
    Sealed (a+6) (nested a r s) := by
  constructor
  · intro v top
    rw [nested,if_pos (show high (a-2) v by unfold high at *; omega)]
    exact outer.1 v top
  intro v le
  unfold nested
  split
  · exact outer.2 v le
  rename_i lo
  have t := inner.2 v (by unfold high at lo; omega)
  omega

theorem nested_metric (a : Int) (outer : Metric r) (inner : Metric s) :
    Metric (nested a r s) := by
  intro v
  unfold nested
  split
  · exact outer v
  exact inner v

theorem nested_id (ff : Upward a f) (gg : Downward a g) (inner : Sealed (a-2) t)
    (v : XY) : compose (compose f t) g v=nested a (compose f g) t v := by
  unfold nested
  split
  · rename_i highV
    have stop : compose f t v=f v := idle_after (inner.1 _ (outer_advance ff v highV))
    exact congrArg (fun u : Token => Token.mk (g u.pos).pos (u.cost+(g u.pos).cost)) stop
  rename_i low
  have e : compose f t v=t v := idle_before (unchanged ff v low)
  have lim := inner.2 v (by unfold high at low; omega)
  rw [idle_after,e]
  rw [e]
  rcases gg (t v).pos with l|l
  · exact l
  exfalso
  omega


def Reads (p : Nat → Perm q) (k : Nat) (f : Flow) :=
  ∀ j : Nat, j<k → ∀ i : Fin q, (f (axis j+1,144*(q:Int)+1+4*(i.val:Int))).pos=
    (axis j+2,140*(q:Int)+4*(((p j).to i).val:Int))

def Tape (n q k : Nat) :=
  ∃ t : Flow, ∀ p : Nat → Perm q, ∃ f g : Flow,
    Sound n (edge k,1) (1,1) f ∧ Sound n (1,1) (edge k,3) g ∧
    Above (edge k) f ∧ Sealed (edge k) t ∧ Metric t ∧ compose f g=t ∧ Reads p k f

theorem edge_low (k : Nat) : edge k=axis k-2 := by unfold edge axis; omega
theorem edge_high (k : Nat) : edge (k+1)=axis k+6 := by unfold edge axis; omega

theorem tape_zero (size : 3≤n) (q : Nat) : Tape n q 0 := by
  let t := line (1,1) (1,3)
  refine ⟨t,fun _ => ⟨unit,t,?_,?_,fun _ _ => rfl,?_,?_,unit_compose _,?_⟩⟩
  · rw [show edge 0=1 by decide]
    apply sound_unit
  · rw [show edge 0=1 by decide]
    apply sound_line <;> simp [ClearRows.InBoard] <;> omega
  · change Sealed 1 (line (1,1) (1,3))
    constructor
    · intro v top
      unfold high at top
      rw [line_right (by decide)]
      split
      · exfalso
        omega
      rfl
    intro v row
    rw [line_right (by decide)]
    split <;> exact row
  · intro v
    dsimp only [t]
    rw [line_right (by decide)]
    split <;> simp [md] <;> omega
  intro j hj
  omega

theorem nested_reads {p : Nat → Perm q} (ff : Upward (axis k) f) (prior : Above (edge k) r)
    (read : Reads p k r)
    (new : ∀ i : Fin q, (f (axis k+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (axis k+2,140*(q:Int)+4*(((p k).to i).val:Int))) : Reads p (k+1) (compose f r) := by
  intro j hj i
  by_cases e : j=k
  · subst j
    rw [idle_after,new]
    apply prior
    rw [new]
    simp only [edge_low]
    omega
  rw [idle_before]
  · exact read j (by omega) i
  apply unchanged ff
  simp only [high,axis]
  omega


theorem tape_step (inner : Tape n q k) (outer : Ribbon n q (axis k)) : Tape n q (k+1) := by
  obtain ⟨t,run⟩ := inner
  obtain ⟨z,band⟩ := outer
  refine ⟨nested (axis k) z t,?_⟩
  intro p
  obtain ⟨r,s,gr,gs,bound,seal,short,old,read⟩ := run p
  obtain ⟨f,g,gf,gg,up,down,eq,tight,obs⟩ := band (p k)
  have eq₀ : compose f g=z := funext eq
  have bound₀ : Sealed (axis k+6) z := eq₀ ▸ shell_bound up down
  have bound₁ : Sealed (axis k-2) t := by rw [←edge_low]; exact seal
  refine ⟨compose f r,compose s g,?_,?_,?_,?_,nested_metric _ tight short,?_,
    nested_reads up bound read obs⟩
  · rw [edge_high]
    apply Sound.join (b:=(axis k-2,1))
    · exact @gf
    rw [←edge_low]
    exact @gr
  · rw [edge_high]
    apply Sound.join (b:=(axis k-2,3))
    · rw [←edge_low]
      exact @gs
    exact @gg
  · intro v le
    have idle : f v=⟨v,0⟩ := by rw [edge_high] at le; rcases up v with e|e; exact e; exfalso; omega
    rw [idle_before idle]
    exact bound _ (by rw [edge_high] at le; rw [edge_low]; omega)
  · rw [edge_high]
    exact nested_bound bound₁ bound₀
  funext v
  rw [←compose_assoc,compose_assoc f r s,old,nested_id up down bound₁,eq₀]

theorem tape_all (size : 3≤n) (fit : edge q≤n)
    (bands : ∀ a : Int, 3≤a → a+6≤n → Ribbon n q a) (k : Nat) (le : k≤q) :
    Tape n q k := by
  induction k with
  | zero => exact tape_zero size q
  | succ k ih =>
    apply tape_step (ih (by omega))
    apply bands <;> unfold edge at fit <;> unfold axis <;> omega

#print axioms tape_all

end Nest
end Geo
