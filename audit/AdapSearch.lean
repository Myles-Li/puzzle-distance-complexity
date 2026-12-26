-- SPDX-License-Identifier: MIT
-- 在同一根电路的所有残式上使用相同的表编号。生成器和判叶只看到具体数据。
import AdapMachine
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace SizeGate.Adaptive
open Threshold Mode
variable {D : Nat → Nat} {p q t : Poly} {c L N z : Nat} {G : Generator} {C : Circuit}

def enumerate : Nat → List Nat
  | 0 => []
  | n+1 => n::enumerate n

theorem enum_len (N : Nat) : (enumerate N).length=N := by
  induction N with
  | zero => rfl
  | succ n ih => simp [enumerate,ih]
theorem enum_mem (N z : Nat) : z∈enumerate N ↔ z<N := by
  induction N with
  | zero => simp [enumerate]
  | succ n ih =>
    simp [enumerate,ih]
    omega

theorem filter_le {X : Type} (f : X → Bool) (L : List X) : (L.filter f).length≤L.length := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    cases e : f y <;> simp [e] <;> omega

def total (p q : Poly) (c : Nat) (C : Circuit) :=
  let L := q.eval (size C)
  slots L (p.eval L) c
def guess (p q : Poly) (c : Nat) (C : Circuit) (z : Nat) :=
  let L := q.eval (size C)
  table L (p.eval L) c z
def truth (D : Nat → Nat) (p q : Poly) (c : Nat) (C : Circuit) : Accept :=
  fun z _ => Honest D (guess p q c C z)
theorem truth_mono (D : Nat → Nat) (p q : Poly) (c : Nat) (C : Circuit) :
    Mono (truth D p q c C) := fun _ _ _ _ => id

def accepts (G : Generator) (p q t : Poly) (c : Nat) (C B : Circuit) (z : Nat) : Bool :=
  trial (guess p q c C z) (G B) (t.eval (size B)) []
def rows (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (_ : Nat) (x : Bits) :=
  let B := restrict C x
  ((enumerate (total p q c C)).filter (accepts G p q t c C B)).map (fun z => (z,0))

theorem rows_count (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (j : Nat) (x : Bits) :
    (rows G p q t c C j x).length≤total p q c C := by
  simp only [rows,List.length_map]
  exact Nat.le_trans (filter_le _ _) (Nat.le_of_eq (enum_len _))

theorem row_spec (j : Nat) (x : Bits) (r : Nat × Nat) :
    r∈rows G p q t c C j x ↔
    r.1<total p q c C ∧ accepts G p q t c C (restrict C x) r.1=true ∧ r.2=0 := by
  simp only [rows,List.mem_map,List.mem_filter,enum_mem]
  constructor
  · rintro ⟨z,⟨a,b⟩,rfl⟩; exact ⟨a,b,rfl⟩
  rintro ⟨a,b,e⟩; exact ⟨r.1,⟨a,b⟩,by rw [← e]⟩

theorem rows_sound (up : Cap D p) (red : Reduction D G q t c)
    (j : Nat) (hj : j≤C.vars) (x : Bits) (hx : x.length=j) :
    feasible C.vars (test C) x ↔
      SomeP (fun r => truth D p q c C r.1 r.2) (rows G p q t c C j x) := by
  let B := restrict C x
  obtain ⟨logic,lim⟩ := red B
  have e := trial_equiv up (limited_raise lim (q.inc (size_restrict C x)))
  rw [restrict_ok C x (by omega),logic,e]
  constructor
  · rintro ⟨z,small,ok,yes⟩
    exact ⟨(z,0),(row_spec _ _ _).mpr ⟨small,yes,rfl⟩,ok⟩
  rintro ⟨r,hr,ok⟩
  obtain ⟨small,yes,_⟩ := (row_spec _ _ _).mp hr
  exact ⟨r.1,small,ok,yes⟩

def depth (p q : Poly) (c : Nat) (C : Circuit) (_ : Nat) := width (total p q c C)
def layer (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) (j : Nat) :=
  frontier [] (child false) (child true) (depth p q c C) (rows G p q t c C) j
def solveM (G : Generator) (p q t : Poly) (c : Nat) (C : Circuit) :=
  takeWitness C (layer G p q t c C C.vars)

theorem depth_bound (p q : Poly) (c : Nat) (C : Circuit) (j : Nat) :
    2^(depth p q c C j)≤2*total p q c C := by
  have pos : 0<total p q c C := slots_pos _ _ _
  have h := Nat.log2_self_le (Nat.ne_of_gt pos)
  unfold depth width
  rw [Nat.pow_succ]
  omega

theorem search_ok (up : Cap D p) (red : Reduction D G q t c) (C : Circuit) :
    Correct C (solveM G p q t c C) ∧
    ∀ j, j≤C.vars → (layer G p q t c C j).length≤min (2^j) (2*total p q c C) := by
  have keys : ∀ j, j≤C.vars → ∀ x : Bits, x.length=j → ∀ r∈rows G p q t c C j x,
      r.1<2^(depth p q c C j) := by
    intro j _ x _ r hr
    exact Nat.lt_trans ((row_spec _ _ _).mp hr).1 (in_width _)
  have logic := rows_sound (C:=C) up red
  have mon := truth_mono D p q c C
  have fw := frontier_ok [] (child false) (child true) (depth p q c C) (rows G p q t c C)
    (truth D p q c C) mon (feasible C.vars (test C)) (fun j x => x.length=j) C.vars rfl
    (fun j hj x hx => ⟨by simp [child,hx],by simp [child,hx],split_feasible _ _ _ _ hj hx⟩)
    keys logic
  have check := witness_decision _ _ _ _ _ mon keys logic
  constructor
  · constructor
    · unfold solveM; rw [takeWitness_exists C]
      exact check.1.symm
    intro w e
    obtain ⟨m,ok⟩ := takeWitness_sound C _ w e
    exact ⟨(fw _ (Nat.le_refl _)).2.2.1 w m,ok⟩
  intro j hj
  obtain ⟨lo,hi,_⟩ := fw j hj
  exact Nat.le_min.mpr ⟨lo,Nat.le_trans hi (depth_bound p q c C j)⟩

end SizeGate.Adaptive
#print axioms SizeGate.Adaptive.rows_count
#print axioms SizeGate.Adaptive.rows_sound
#print axioms SizeGate.Adaptive.search_ok
