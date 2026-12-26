-- SPDX-License-Identifier: MIT
-- 有界洪泛。每轮找一条从已知占位或种子门到未占大格的边。找不到即完成。
import Lattice
import WindCode

namespace Upper

namespace Scan
variable {α : Type} {test : α → Bool} {x : α} {xs : List α}

def pick (test : α → Bool) : List α → Option α
  | [] => none
  | y::ys => if test y then some y else pick test ys

theorem found (hit : pick test xs = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [pick] at hit
    split at hit
    · next yes =>
      have eq := Option.some.inj hit
      subst y
      exact ⟨by simp,yes⟩
    obtain ⟨mem,pass⟩ := ih hit
    exact ⟨List.mem_cons.mpr (.inr mem),pass⟩

theorem empty (no : pick test xs = none) (mem : x ∈ xs) : test x ≠ true := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [pick] at no
    split at no
    · contradiction
    next diff =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact diff
      exact ih no mem

def attempts (test : α → Bool) : List α → Nat
  | [] => 0
  | y::ys => if test y then 1 else attempts test ys + 1

theorem effort (test : α → Bool) (xs : List α) : attempts test xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => rw [attempts,List.length_cons];split <;> omega

end Scan

namespace Lattice
open TileCharge Pipe

abbrev Edge := Cell × Side

def proposals : List Cell → List Edge
  | [] => []
  | q::qs => (q,.north)::(q,.east)::(q,.south)::(q,.west)::proposals qs

theorem proposals_mem {q : Cell} {qs : List Cell} (mem : q ∈ qs) (d : Side) :
    (q,d) ∈ proposals qs := by
  induction qs with
  | nil => contradiction
  | cons p qs ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · cases d <;> simp [proposals]
    simp [proposals,ih mem]

theorem proposals_length (qs : List Cell) : (proposals qs).length = 4*qs.length := by
  induction qs with
  | nil => rfl
  | cons p t ih => simp [proposals,ih]; omega

structure Data where
  field : Cell → Bool
  sockets : Cell → Side → Bool
  list : List Cell

def Data.works (b : Data) (seen : List Cell) (e : Edge) :=
  let p := step e.1 e.2.opp
  (b.sockets p e.2 || decide (p ∈ seen)) && b.field e.1 && decide (e.1 ∉ seen)

def Data.next (b : Data) (seen : List Cell) := Scan.pick (b.works seen) (proposals b.list)

def Data.extend (b : Data) : Nat → Mosaic → List Cell → Mosaic
  | 0,a,_ => a
  | k+1,a,seen =>
    match b.next seen with
    | none => a
    | some (q,d) => b.extend k (.glue a (.grid q) (step q d.opp) q d) (q::seen)

def Data.grow (b : Data) (seed : Mosaic) := b.extend b.list.length seed []

structure Data.Spec (b : Data) (s : Set) (ports : Cell → Side → Prop) : Prop where
  admits : ∀ p, b.field p = true ↔ s p
  seeds : ∀ p d, b.sockets p d = true ↔ ports p d
  finite : ∀ p, s p → p ∈ b.list

variable {s : Set} {b : Data} {ports : Cell → Side → Prop} {a seed : Mosaic}
variable {seen : List Cell} {p q : Cell} {d : Side}

theorem forth (q : Cell) (d : Side) : step (step q d.opp) d = q := by
  cases d <;> simp [step,east,west,north,south,Side.opp] <;> omega

theorem Data.Spec.advance (ok : b.Spec s ports) (hit : b.next seen = some (q,d)) :
    (ports (step q d.opp) d ∨ step q d.opp ∈ seen) ∧ s q ∧ q ∉ seen := by
  have allowed := (Scan.found hit).2
  simp [works,ok.admits,ok.seeds] at allowed
  exact ⟨allowed.1.1,allowed.1.2,allowed.2⟩

theorem Data.Spec.stop (ok : b.Spec s ports) (halt : b.next seen = none)
    (old : ports p d ∨ p ∈ seen) (use : s (step p d)) : step p d ∈ seen := by
  by_cases present : step p d ∈ seen
  · exact present
  have missing := Scan.empty halt (proposals_mem (ok.finite _ use) d)
  have allowed : b.works seen (step p d,d) = true := by
    simp [Data.works,back,ok.admits,ok.seeds,use,present,old]
  exact False.elim (missing allowed)

def region (seen : List Cell) : Set := fun p => p ∈ seen

theorem Data.Spec.insert (ok : b.Spec s ports) (src : Source s seed ports)
    (grid : ∀ p, s p → Aligned p) (hit : b.next seen = some (q,d))
    (h : Build seed ports s (region seen) a) :
    Build seed ports s (region (q::seen)) (.glue a (.grid q) (step q d.opp) q d) := by
  obtain ⟨old,mem,new⟩ := ok.advance hit
  have valid : s (step (step q d.opp) d) := by rwa [forth]
  have absent : ¬ region seen (step (step q d.opp) d) := by rwa [forth]
  have next := bump src grid h old valid absent
  rw [forth] at next
  have eq : region (q::seen) = (fun p => region seen p ∨ p = q) := by
    funext p
    apply propext
    simp [region,or_comm]
  rwa [eq]

theorem Data.Spec.extend (ok : b.Spec s ports) (src : Source s seed ports)
    (grid : ∀ p, s p → Aligned p) (connected : Grows s ports)
    (k : Nat) {rest : List Cell} (room : rest.length ≤ k)
    (h : Build seed ports s (region seen) a)
    (cover : ∀ p, s p → p ∈ seen ∨ p ∈ rest) : Build seed ports s s (b.extend k a seen) := by
  induction k generalizing seen rest a with
  | zero =>
    have eq : region seen = s := by
      funext p
      apply propext
      exact ⟨h.sub _,fun hp => (cover p hp).resolve_right
        (by cases rest <;> simp at room ⊢)⟩
    rw [eq] at h
    exact h
  | succ k ih =>
    rw [Data.extend]
    cases pick : b.next seen with
    | none =>
      have all := connected (region seen)
        (fun p d entry => ok.stop pick (.inl entry) (src.outlet p d entry).2)
        (fun _ _ old _ needs => ok.stop pick (.inr old) needs)
      have eq : region seen = s := funext (fun p => propext ⟨h.sub p,all p⟩)
      rw [eq] at h
      exact h
    | some e =>
      obtain ⟨q,d⟩ := e
      obtain ⟨_,mem,new⟩ := ok.advance pick
      obtain ⟨shorter,len,keep⟩ := pop ((cover q mem).resolve_left new)
      apply ih (rest := shorter) (by omega) (ok.insert src grid pick h)
      intro p hp
      rcases cover p hp with old|left
      · exact .inl (List.mem_cons.mpr (.inr old))
      rcases keep _ left with eq|still
      · exact .inl (List.mem_cons.mpr (.inl eq))
      exact .inr still

theorem Data.Spec.grows (ok : b.Spec s ports) (src : Source s seed ports)
    (grid : ∀ p, s p → Aligned p) (connected : Grows s ports) :
    Build seed ports s s (b.grow seed) := by
  have initial : Build seed ports s (region []) seed := by
    rw [show region [] = (fun _ => False) from by funext p; simp [region]]
    exact first src
  exact ok.extend src grid connected b.list.length (Nat.le_refl _) initial
    (fun p hp => .inr (ok.finite _ hp))

#print axioms Data.Spec.grows

def Data.effort (b : Data) : Nat → List Cell → Nat
  | 0,_ => 0
  | k+1,seen =>
    Scan.attempts (b.works seen) (proposals b.list) +
      match b.next seen with
      | none => 0
      | some (q,_) => b.effort k (q::seen)

theorem Data.estimate (b : Data) (k : Nat) (a : Mosaic) (seen : List Cell) :
    b.effort k seen ≤ k*(4*b.list.length) ∧
      (b.extend k a seen).count ≤ a.count+4*k := by
  induction k generalizing a seen with
  | zero => simp [Data.extend,Data.effort]
  | succ k ih =>
    have scans := Scan.effort (b.works seen) (proposals b.list)
    rw [proposals_length] at scans
    rw [effort,Data.extend,Nat.succ_mul]
    cases z : b.next seen with
    | none =>
      have pos := Nat.zero_le (k*(4*b.list.length))
      simp;omega
    | some e =>
      obtain ⟨q,d⟩ := e
      have e := ih (.glue a (.grid q) (step q d.opp) q d) (q::seen)
      have count : (Mosaic.glue a (.grid q) (step q d.opp) q d).count = a.count+4 := rfl
      rw [count] at e
      simp only
      omega

def Data.without (b : Data) (p : Cell) : Data :=
  ⟨fun x => b.field x && decide (x ≠ p),
   fun q d => decide (q=p) && b.field (step q d) && decide (step q d ≠ p),
   b.list⟩

def Data.plain (b : Data) (p : Cell) := (b.without p).grow (.grid p)

theorem Data.plain_ok (accept : ∀ q, b.field q = true ↔ s q)
    (finite : ∀ q, s q → q ∈ b.list) (grid : ∀ q, s q → Aligned q)
    (g : Connected s) (init : s p) : Built s (b.plain p) := by
  let y := fun q => s q ∧ q ≠ p
  let outlets := fun q d => q = p ∧ y (step q d)
  have valid : (b.without p).Spec y outlets := by
    refine ⟨?_,?_,fun q hp => finite _ hp.1⟩
    · intro q
      simp [without,y,accept]
    intro q d
    simp [without,outlets,y,accept,and_assoc]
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
  have z := valid.grows src (fun q h => grid q h.1) growth
  refine ⟨z.legal,?_,?_⟩
  · intro i
    rw [plain,z.points,Mosaic.grid_occ]
    constructor
    · rintro (bp | ⟨q,hq,bq⟩)
      · exact ⟨p,init,bp⟩
      exact ⟨q,hq.1,bq⟩
    · rintro ⟨q,hq,bq⟩
      by_cases eq : q = p
      · subst q
        exact .inl bq
      exact .inr ⟨q,⟨hq,eq⟩,bq⟩
  intro q hq d empty
  by_cases eq : q = p
  · subst q
    exact z.keep _ _ (Mosaic.grid_free _ _) (fun u => u.2 rfl) (fun u => empty u.2.1)
  refine z.faces q ⟨hq,eq⟩ d (fun u => empty u.1) (.inr ?_)
  intro blocked
  have x := (Mosaic.grid_occ _ _).mp blocked
  have aligned : Aligned (step q d) := by
    have a := grid _ hq
    cases d <;> simp [step,east,west,north,south,Aligned] at * <;> omega
  have same := collision aligned (grid _ init) (Side.faces (touches q d)).1 x
  exact empty (same.symm ▸ init)

#print axioms Data.plain_ok
#print axioms Data.estimate

-- MARKER
end Lattice
end Upper
