-- SPDX-License-Identifier: MIT
-- 不超过三个互异输入的保序筛选。由覆盖、无重复和一对先后关系求出全部可能顺序。
import MDCallPins
namespace MDCalls
open MDScene MDFlow MDVisit
variable {U : Type} {x y z : U} {us : List U}

theorem one (clean : Fresh us) (cover : ∀ u,u∈us ↔ u=x) : us=[x] := by
  cases us with
  | nil => have h := (cover x).mpr rfl; contradiction
  | cons a rest =>
    have eq := (cover a).mp (by simp)
    subst a
    cases rest with
    | nil => rfl
    | cons b more =>
      have same := (cover b).mp (by simp)
      exact False.elim (clean.1 (by simp [same]))

theorem two (diff : x≠y) (clean : Fresh us) (cover : ∀ u,u∈us ↔ u=x ∨ u=y) :
    us=[x,y] ∨ us=[y,x] := by
  cases us with
  | nil => have h := (cover x).mpr (.inl rfl); contradiction
  | cons a rest =>
    rcases (cover a).mp (by simp) with ea|ea
    all_goals subst a
    · left
      apply congrArg (List.cons x)
      apply one clean.2
      intro u
      constructor
      · intro mem
        exact ((cover u).mp (List.mem_cons_of_mem _ mem)).resolve_left
          (fun eq => clean.1 (eq ▸ mem))
      intro e
      subst u
      exact (List.mem_cons.mp ((cover y).mpr (.inr rfl))).resolve_left (Ne.symm diff)
    right
    apply congrArg (List.cons y)
    apply one clean.2
    intro u
    constructor
    · intro mem
      exact ((cover u).mp (List.mem_cons_of_mem _ mem)).resolve_right
        (fun eq => clean.1 (eq ▸ mem))
    intro e
    subst u
    exact (List.mem_cons.mp ((cover x).mpr (.inl rfl))).resolve_left diff

theorem ordered_two (diff : x≠y) (clean : Fresh us) (cover : ∀ u,u∈us ↔ u=x ∨ u=y)
    (order : Before x y us) : us=[x,y] := by
  rcases two diff clean cover with hit|rfl
  · exact hit
  rcases before_cons.mp order with h|h
  · exact False.elim (diff h.1.symm)
  exact False.elim ((show y∉[x] by simp [Ne.symm diff]) h.second)

theorem three (xy : x≠y) (xz : x≠z) (yz : y≠z) (clean : Fresh us)
    (cover : ∀ u,u∈us ↔ u=x ∨ u=y ∨ u=z) (order : Before x y us) :
    us=[x,y,z] ∨ us=[x,z,y] ∨ us=[z,x,y] := by
  cases us with
  | nil => have h := order.first;contradiction
  | cons a rest =>
    rcases (cover a).mp (by simp) with ea|ea|ea
    all_goals subst a
    · have sub (u) : u∈rest ↔ u=y ∨ u=z := by
        constructor
        · intro mem
          exact ((cover u).mp (List.mem_cons_of_mem _ mem)).resolve_left
            (fun eq => clean.1 (eq ▸ mem))
        intro mem
        exact (List.mem_cons.mp ((cover u).mpr (.inr mem))).resolve_left
          (by rintro rfl;exact mem.elim xy xz)
      rcases two yz clean.2 sub with rfl|rfl <;> simp
    · rcases before_cons.mp order with h|h
      · exact False.elim (xy h.1.symm)
      exact False.elim (clean.1 h.second)
    have sub (u) : u∈rest ↔ u=x ∨ u=y := by
      constructor
      · intro mem
        rcases (cover u).mp (List.mem_cons_of_mem _ mem) with eq|eq|eq
        · exact .inl eq
        · exact .inr eq
        exact False.elim (clean.1 (eq ▸ mem))
      intro mem
      have hit := (cover u).mpr (mem.imp_right Or.inl)
      exact (List.mem_cons.mp hit).resolve_left (by
        rintro rfl
        exact mem.elim (Ne.symm xz) (Ne.symm yz))
    have pre := (before_cons.mp order).resolve_left (fun h => xz h.1.symm)
    exact .inr (.inr (congrArg (List.cons z) (ordered_two xy clean.2 sub pre)))

theorem fresh_filter (clean : Fresh us) (p : U → Bool) : Fresh (us.filter p) := by
  induction us with
  | nil => trivial
  | cons a us ih =>
    rw [List.filter_cons]
    split
    · exact ⟨fun h => clean.1 (List.mem_filter.mp h).1,ih clean.2⟩
    exact ih clean.2

theorem before_filter (p : U → Bool) (a : p x=true) (b : p y=true) :
    Before x y (us.filter p) ↔ Before x y us := by
  induction us with
  | nil => exact iff_of_false (fun h => nomatch h.first) (fun h => nomatch h.first)
  | cons c us ih =>
    rw [List.filter_cons]
    split
    · simp only [before_cons,List.mem_filter,b,and_true,ih]
    next bad =>
      have ne : c≠x := fun eq => bad (eq.symm ▸ a)
      rw [before_cons,ih]
      simp [ne]

variable {T C X : Type} [DecidableEq T] [DecidableEq C] [DecidableEq X]
  {g : Node T C X} {i j : Mark T C X} {xs : List (Mark T C X)} {cs : Calls T C X}

def restrict (g : Node T C X) (xs : List (Mark T C X)) :=
  xs.filter (fun i => decide (node i=g))

theorem mem_restrict : i∈restrict g xs ↔ i∈xs ∧ node i=g := by
  simp [restrict,List.mem_filter]

theorem pre_restrict (a : node i=g) (b : node j=g) :
    Before i j (restrict g xs) ↔ Before i j xs :=
  before_filter _ (by simp [a]) (by simp [b])

theorem in_project (g : Node T C X) (cs : Calls T C X) :
    (project g cs).map Prod.fst=restrict g (cs.map Prod.fst) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold project restrict at *
    rw [List.filter_cons,List.map_cons Prod.fst,List.filter_cons]
    split <;> simp_all

theorem restrict_build (g : Node T C X) (ρ : T → Bool) (xs : List (Mark T C X)) :
    project g (build ρ xs)=build ρ (restrict g xs) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold project build restrict at *
    simp only [List.map_cons,List.filter_cons,pair] at *
    split <;> simp_all [pair]

theorem inputs (ρ : T → Bool) (xs : List (Mark T C X)) : (build ρ xs).map Prod.fst=xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    unfold build at *
    rw [List.map_cons,List.map_cons,ih]
    rfl

#print axioms ordered_two
#print axioms three
#print axioms pre_restrict
#print axioms in_project
#print axioms restrict_build
#print axioms inputs

-- MARKER
end MDCalls
