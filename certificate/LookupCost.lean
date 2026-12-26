-- SPDX-License-Identifier: MIT
-- 扫描一次交口与所有管的无向边，将边表缓存。对每次可能的粗格查询计一次。
import SurveyArea
import ActivationCost

namespace Upper.Effort
variable {α : Type}

def someTrue (f : α → Meter Bool) : List α → Meter Bool
  | [] => ⟨false,0⟩
  | x::xs =>
    let p := f x
    if p.out then ⟨true,p.cost⟩ else
      let t := someTrue f xs
      ⟨t.out,p.cost+t.cost⟩

theorem someTrue_eq (f : α → Meter Bool) (g : α → Bool)
    (eq : ∀ x, (f x).out = g x) (xs : List α) : (someTrue f xs).out = xs.any g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [someTrue,List.any,eq]
    cases g x <;> simp [ih]

theorem someTrue_bound {f : α → Meter Bool} {k : Nat}
    (le : ∀ x, (f x).cost ≤ k) (xs : List α) :
    (someTrue f xs).cost ≤ xs.length*k := by
  induction xs with
  | nil => simp [someTrue]
  | cons x xs ih =>
    have hx := le x
    have := Nat.zero_le (xs.length*k)
    simp only [List.length_cons,Nat.succ_mul,someTrue]
    split <;> simp only <;> omega

def keep (f : α → Meter Bool) : List α → Meter (List α)
  | [] => ⟨[],0⟩
  | x::xs =>
    let p := f x
    let t := keep f xs
    ⟨if p.out then x::t.out else t.out,p.cost+t.cost⟩

theorem keep_eq (f : α → Meter Bool) (g : α → Bool)
    (eq : ∀ x, (f x).out = g x) (xs : List α) : (keep f xs).out = xs.filter g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [keep,List.filter,eq,ih]
    cases g x <;> rfl

theorem keep_bound {f : α → Meter Bool} {k : Nat} (le : ∀ x, (f x).cost ≤ k) (xs : List α) :
    (keep f xs).cost ≤ xs.length*k := by
  induction xs with
  | nil => simp [keep]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (le x) ih

end Upper.Effort

namespace Upper.Forge.Survey
open TileCharge Coarse Effort
open Grid (Kit)
def southTest (ids : List Nat) (f : Lookup) (p : Cell) (j : Nat) :=
  someTrue (fun k => ⟨decide (j ≠ k) && f p (southOf p) k,1⟩) ids

def pairTest (ids : List Nat) (f : Lookup) (p : Cell) (j : Nat) : Meter Bool :=
  let hit := southTest ids f p j
  ⟨f p (eastOf p) j && hit.out,1+hit.cost⟩

def jointTest (ids : List Nat) (f : Lookup) (p : Cell) : Meter Bool :=
  let a := someTrue (pairTest ids f p) ids
  ⟨decide (p ≠ source) && a.out,a.cost⟩

theorem joint_eq (ids : List Nat) (f : Lookup) (p : Cell) :
    (jointTest ids f p).out = junction ids f p := by
  unfold jointTest junction
  simp only
  congr 1
  apply someTrue_eq
  intro j
  unfold pairTest southTest
  simp only
  congr 1
  exact someTrue_eq _ _ (fun _ => rfl) _

theorem joint_bound (ids : List Nat) (f : Lookup) (p : Cell) :
    (jointTest ids f p).cost ≤ ids.length*(1+ids.length) := by
  apply someTrue_bound (f := pairTest ids f p)
  intro j
  have south : (southTest ids f p j).cost ≤ ids.length*1 :=
    someTrue_bound (f := fun k => ⟨decide (j≠k) && f p (southOf p) k,1⟩)
      (fun _ => Nat.le_refl _) _
  exact Nat.add_le_add_left (by simpa using south) 1

def wires (d : Nat) (f : Lookup) (j : Nat) :=
  keep (fun e : Segment => ⟨f e.low e.high j,1⟩) (candidates d)

abbrev Book := List (Nat × List Segment)

def tabulate (d : Nat) (f : Lookup) : List Nat → Meter Book
  | [] => ⟨[],0⟩
  | j::ids =>
    let a := wires d f j
    let b := tabulate d f ids
    ⟨(j,a.out)::b.out,a.cost+b.cost⟩

def read : Book → Nat → Option (List Segment)
  | [],_ => none
  | (j,w)::t,i => if i=j then some w else read t i

#print axioms joint_eq
#print axioms joint_bound

theorem read_ok (d : Nat) (f : Lookup) (j : Nat) (ids : List Nat) (mem : j ∈ ids) :
    read (tabulate d f ids).out j = some (wires d f j).out := by
  induction ids with
  | nil => contradiction
  | cons i ids ih =>
    simp only [tabulate,read]
    split
    · next eq => rw [eq]
    next ne => exact ih ((List.mem_cons.mp mem).resolve_left ne)

theorem tabulate_bound (d : Nat) (f : Lookup) (ids : List Nat) :
    (tabulate d f ids).cost ≤ 2*(d*d)*ids.length := by
  induction ids with
  | nil => simp [tabulate]
  | cons j ids ih =>
    have h : (wires d f j).cost ≤ (candidates d).length*1 :=
      keep_bound (f := fun e : Segment => ⟨f e.low e.high j,1⟩) (fun _ => Nat.le_refl _) _
    rw [candidates_size,Nat.mul_one] at h
    simp only [tabulate,List.length_cons,Nat.mul_succ]
    omega

def cached (r : Kit) (n : Nat) (f : Lookup) : Meter Survey :=
  let d := spanOf r n
  let t := tabulate d f r.ids
  let v := keep (jointTest r.ids f) (cells d)
  ⟨⟨fun j => (read t.out j).getD [], v.out⟩,t.cost+v.cost⟩

theorem cached_edges (r : Kit) (n : Nat) (f : Lookup) (j : Nat) (mem : j ∈ r.ids) :
    (cached r n f).out.edges j = (scan r n f).edges j := by
  simp only [cached,read_ok _ _ _ _ mem,Option.getD,scan,wires]
  exact keep_eq _ _ (fun _ => rfl) _

theorem cached_vertices (r : Kit) (n : Nat) (f : Lookup) :
    (cached r n f).out.vertices = (scan r n f).vertices :=
  keep_eq _ _ (joint_eq r.ids f) _

variable {r : Kit} {n : Nat} {f : Lookup}

theorem cached_ok (h : Spec r n) (names : Named r) (ok : Correct r f) :
    (cached r n f).out.Ok r := by
  have regular := scan_ok h names ok
  constructor
  · intro j mem
    rw [cached_edges r n f j mem]
    exact regular.accurate _ mem
  rw [cached_vertices]
  exact regular.hubs

theorem cached_bound (h : Spec r n) (f : Lookup) : (cached r n f).cost ≤ 6*(n*n) := by
  apply Nat.le_trans _ (lookup_bound h)
  let d := spanOf r n
  have t := tabulate_bound d f r.ids
  have v := keep_bound (f := jointTest r.ids f) (joint_bound r.ids f) (cells d)
  rw [cells_size,Nat.mul_add r.ids.length,Nat.mul_one,Nat.mul_add] at v
  rw [Nat.mul_assoc 2] at t
  change (tabulate d f r.ids).cost + (keep (jointTest r.ids f) (cells d)).cost ≤
    4*(d*d)*r.ids.length + (d*d)*r.ids.length + (d*d)*(r.ids.length*r.ids.length)
  rw [Nat.mul_assoc 4]
  omega

#print axioms cached_ok
#print axioms cached_bound

-- 缓存只保存确实会读取的管。其余管的空表不会被活动构件引用。
theorem sites_eq (r : Kit) (n : Nat) (f : Lookup) (j : Nat) (mem : j ∈ r.ids) (b i : Bool) :
    (cached r n f).out.sites r j b i = (scan r n f).sites r j b i := by
  rw [sites,sites,cached_edges r n f j mem]
  generalize (scan r n f).edges j = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [collect,List.map_append,ih,line,start,stop,trim,cached_vertices]

theorem cached_total (h : Spec r n) (names : Named r) (ok : Correct r f) :
    Rates.sum ((cached r n f).out.bothSlots r) r.ids ≤ n*n := by
  apply Nat.le_trans _ (slot_total h names ok)
  apply Rates.sum_mono
  intro j mem
  simp only [bothSlots,sites_eq r n f j mem,Nat.le_refl]

def prepare (r : Kit) (n : Nat) (f : Lookup) (h : Spec r n) (names : Named r)
    (ok : Correct r f) : Factory r :=
  Survey.produce (cached_ok h names ok) h

#print axioms cached_total
#print axioms prepare

-- MARKER
end Upper.Forge.Survey
