-- SPDX-License-Identifier: MIT
import GridDuo
import GridPartition

/-!
两值距离、每盘所有最短解同向，以及给定首步和任选首步的共同性。
方向的结论覆盖两个分支费用打平时的所有最短解。
-/
namespace Grid.Duo
open Physical PuzzleLogic SwitchCost
variable {m r n : Nat} {f : Statement m (Fin r)} {p : Panel (dim m+1)}
    {β : Pos n} {A : Board n} {i : Bool}

def CommonMust (β : Pos n) (C : Board n → Prop) (i : Bool) :=
  ∀ A, C A → Reach (ordinary β) A → Must β A i

def Single (o : Offer) : Prop :=
  ∀ A, o.fill A → (Exact o.rule A o.K ∨ Exact o.rule A (o.K+2)) ∧
    ∃ i, Via o.blank A i ∧ Must o.blank A i ∧
      ∀ u, Optimal o.rule A u → OnlySide o.blank u i

theorem bool_value (i j : Bool) (h : i=true ↔ j=true) : i=j := by
  cases i <;> cases j <;> simp at *

theorem via (h : Oriented p (Directed (formula f)) Prod.fst)
    (w : Word m) (i : Bool) :
    Via p.blank (Face.entry p zero1 w) i ↔ (i=true ↔ Fails f w) := by
  rw [Face.entry,h.via (live f)]
  constructor
  · rintro ⟨u,⟨j,y⟩,opt,eq⟩
    rw [←eq]
    exact (best opt).2.2
  intro test
  obtain ⟨u,⟨j,y⟩,opt⟩ := Census.exists_best (live f) (print w)
  exact ⟨u,_,opt,bool_value j i ((best opt).2.2.trans test.symm)⟩

theorem must (h : Oriented p (Directed (formula f)) Prod.fst)
    (w : Word m) (i : Bool) :
    Must p.blank (Face.entry p zero1 w) i ↔ (i=true ↔ Fails f w) := by
  rw [Face.entry,h.must (live f)]
  constructor
  · intro all
    obtain ⟨u,⟨j,y⟩,opt⟩ := Census.exists_best (live f) (print w)
    rw [←all _ _ opt]
    exact (best opt).2.2
  rintro test u ⟨j,y⟩ opt
  exact bool_value j i ((best opt).2.2.trans test.symm)

theorem levels (h : Oriented p (Directed (formula f)) Prod.fst) (w : Word m) :
    let A := Face.entry p zero1 w
    (Exact p.rule A p.base ∨ Exact p.rule A (p.base+2)) ∧
    (Exact p.rule A p.base ↔ Cheap f w) := by
  obtain ⟨u,⟨i,y⟩,opt⟩ := Census.exists_best (live f) (print w)
  obtain ⟨cap,cheap,_⟩ := best opt
  have e := ((h.complete.standard h.valid).exact (live f) (print w)
    (distance (print w) u)).mpr ⟨⟨u,_,opt.1,rfl⟩,opt.2⟩
  change Exact p.rule (Face.entry p zero1 w) (p.base+2*distance (print w) u) at e
  constructor
  · by_cases low : distance (print w) u=0
    · rw [low] at e
      exact .inl e
    rw [show distance (print w) u=1 by omega] at e
    exact .inr e
  constructor
  · intro now
    have eq := e.unique now
    exact cheap.mp (by omega)
  intro hit
  rw [cheap.mpr hit] at e
  exact e

theorem single (h : Oriented p (Directed (formula f)) Prod.fst) :
    Single (Face.mask p zero1) := by
  intro A ok
  obtain ⟨w,rfl⟩ := (Face.cube h.complete _).onto A ok
  obtain ⟨u,⟨i,y⟩,opt⟩ := Census.exists_best (live f) (print w)
  have val := (best opt).2.2
  refine ⟨(levels h w).1,i,(via h w _).mpr val,(must h w _).mpr val,?_⟩
  intro qs shortest
  obtain ⟨v,⟨j,b⟩,hit,_,side⟩ := h.decode (live f) (print w) qs shortest
  have eq : i=j := bool_value _ _ (val.trans (best hit).2.2.symm)
  rw [eq]
  exact side

#print axioms via
#print axioms must
#print axioms levels
#print axioms single

def NoAnswer (f : Statement m (Fin r)) (x : Bits m) := ¬∃ y, Holds f x y
def Yes (f : Statement m (Fin r)) := ∀ x, ∃ y, Holds f x y

theorem fails_center (f : Statement m (Fin r)) (x : Bits m) :
    Fails f (center x) ↔ NoAnswer f x := by
  simp only [Fails,(known x).1,(known x).2,true_and,NoAnswer]

theorem uniform (f : Statement m (Fin r)) (i : Bool) :
    (∀ w, i=true ↔ Fails f w) ↔ i=false ∧ Yes f := by
  constructor
  · intro test
    let x := zeros m
    have flag : i=false := by
      cases a : i with
      | false => rfl
      | true =>
        have high := ((test (cat (cat x x) one1)).mp a).1.2
        rw [one1,(pair x x true).2.2] at high
        contradiction
    refine ⟨flag,fun y => Classical.byContradiction (fun bad => ?_)⟩
    have pos := (test _).mpr ((fails_center _ _).mpr bad)
    exact Bool.false_ne_true (flag.symm.trans pos)
  rintro ⟨rfl,ok⟩ w
  exact ⟨fun eq => False.elim (Bool.false_ne_true eq),fun no => False.elim (no.2 (ok _))⟩

theorem common (h : Oriented p (Directed (formula f)) Prod.fst) (i : Bool) :
    let o := Face.mask p zero1
    (Common o.blank o.fill i ↔ i=false ∧ Yes f) ∧
    (CommonMust o.blank o.fill i ↔ i=false ∧ Yes f) := by
  have cube := Face.cube h.complete zero1
  have reach (w : Word m) : Reach p.rule (Face.entry p zero1 w) :=
    (h.complete.standard h.valid).reach (live f) (print w)
  dsimp only
  rw [←uniform]
  constructor
  · constructor
    · exact fun all w => (via h w i).mp (all _ (cube.ok w) (reach w))
    intro test A ok _
    obtain ⟨w,rfl⟩ := cube.onto A ok
    exact (via h w i).mpr (test w)
  constructor
  · exact fun all w => (must h w i).mp (all _ (cube.ok w) (reach w))
  intro test A ok _
  obtain ⟨w,rfl⟩ := cube.onto A ok
  exact (must h w i).mpr (test w)

theorem count_fails (f : Statement m (Fin r)) (k : Nat) :
    Number (Fails f) k ↔ Number (NoAnswer f) k := by
  have push {j : Nat} (n : Number (NoAnswer f) j) : Number (Fails f) j := by
    obtain ⟨xs,⟨simple,all⟩,len⟩ := n
    have one (x y : Bits m) (eq : center x=center y) : x=y := by
      have same := congrArg left eq
      rwa [(known x).1,(known y).1] at same
    refine ⟨xs.map center,⟨simple.map _ one,?_⟩,by rw [List.length_map,len]⟩
    intro w
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hit,rfl⟩
      exact (fails_center _ _).mpr ((all _).mp hit)
    intro fail
    exact ⟨left w,(all _).mpr fail.2,(canonical w fail.1).symm⟩
  refine ⟨?_,push⟩
  intro count
  obtain ⟨_,n⟩ := bitsHaveNumber (NoAnswer f)
  rwa [count.unique (push n)]

theorem count (h : Oriented p (Directed (formula f)) Prod.fst) (k : Nat) :
    let o := Face.mask p zero1
    (Census.tally o Via k ↔ Number (NoAnswer f) k) ∧
    (Census.tally o Must k ↔ Number (NoAnswer f) k) := by
  have cube := Face.cube h.complete zero1
  refine ⟨(cube.parsimonious (H:=Fails f) (T:=fun A => Via p.blank A true) ?_ _).trans
    (count_fails _ _),(cube.parsimonious (H:=Fails f) (T:=fun A => Must p.blank A true) ?_ _).trans
    (count_fails _ _)⟩
  · intro w
    simpa only [iff_true,true_iff] using via h w true
  intro w
  simpa only [iff_true,true_iff] using must h w true

#print axioms uniform
#print axioms common
#print axioms count_fails
#print axioms count


def issue (f : Statement m (Fin r)) := Face.mask (Grid.direct (formula f)) zero1

/-- 边长只用原公式大小和变量个数。即使 m=0，末位为一的混合前缀也能排除另一个
全局共同方向。每个补全的最短路首步和末步为同一条边，并且不访问另一条边的邻格。 -/
theorem joint (f : Statement m (Fin r)) :
    let o := issue f
    o.n ≤ degreeFive (dim m+1) r (f.size+8*m+32) ∧ o.Legal (dim m) ∧ Single o ∧
    (∀ i, (Common o.blank o.fill i ↔ i=false ∧ Yes f) ∧
      (CommonMust o.blank o.fill i ↔ i=false ∧ Yes f)) ∧
    ((∃ i, Common o.blank o.fill i) ↔ Yes f) ∧
    ((∃ i, CommonMust o.blank o.fill i) ↔ Yes f) ∧
    ∀ k, (Census.tally o Via k ↔ Number (NoAnswer f) k) ∧
      (Census.tally o Must k ↔ Number (NoAnswer f) k) := by
  have h := (direct_ok (formula f)).2
  refine ⟨Census.direct_bounded _ _ _ (Nat.le_refl _) (size f),
    Face.legal h.complete _,single h,common h,?_,?_,count h⟩
  · exact ⟨fun ⟨i,c⟩ => ((common h i).1.mp c).2,
      fun yes => ⟨false,(common h false).1.mpr ⟨rfl,yes⟩⟩⟩
  exact ⟨fun ⟨i,c⟩ => ((common h i).2.mp c).2,
    fun yes => ⟨false,(common h false).2.mpr ⟨rfl,yes⟩⟩⟩

#print axioms issue
#print axioms joint

end Grid.Duo
