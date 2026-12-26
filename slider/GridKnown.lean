-- SPDX-License-Identifier: MIT
import GridDuoUpper

/-!
固定一个已知最优长度的承诺版本。共同必选首步用一份反例即可推翻，
若每盘最优首步唯一，则共同可选与共同必选等价。反向直接编译不可满足性。
-/
namespace Grid.Duo
open Physical PuzzleLogic SwitchCost PuzzleLogic.Form
variable {n L K m : Nat} {β : Pos n} {p q : Board n} {C : Board n → Prop}

def Level (β : Pos n) (C : Board n → Prop) (K : Nat) :=
  ∀ A, C A → Reach (ordinary β) A → Exact (ordinary β) A K

def Unanimous (β : Pos n) (C : Board n → Prop) :=
  ∀ A, C A → Reach (ordinary β) A → ∃ i, Must β A i

def fixedTest (β : Pos n) (L K : Nat) (p q : Board n) (i : Bool)
    (c : Bits (ChallengeSize n L)) :=
  let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
  let u := tailPart (CodeSize n) (PathSize n L) c
  !(filledTest p q A && Pass β L A K u) || startsTest i (unpackPath β L u)

theorem same_test (cap : Cap (ordinary β) L)
    (h : Unanimous β C) (i : Bool) :
    Common β C i ↔ CommonMust β C i := by
  constructor
  · intro all A fill reach
    obtain ⟨j,v⟩ := h _ fill reach
    obtain ⟨u,opt,x⟩ := all _ fill reach
    exact (Starts.unique (v.2 _ opt) x) ▸ v
  intro all A fill reach
  obtain ⟨_,d,_⟩ := Reach.minimum cap reach
  obtain ⟨w,ok,e⟩ := d.value
  have opt := (d.optimal ok).mpr e
  exact ⟨_,opt,(all _ fill reach).2 _ opt⟩

theorem fixed_bits (cap : Cap (ordinary β) L) (h : Level β (Filled p q) K) (i : Bool) :
    CommonMust β (Filled p q) i ↔ ∀ c, fixedTest β L K p q i c=true := by
  constructor
  · intro all c
    let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) c)
    let u := tailPart (CodeSize n) (PathSize n L) c
    let w := unpackPath β L u
    rw [fixedTest,Bool.or_eq_true]
    by_cases v : (filledTest p q A && Pass β L A K u)=true
    · obtain ⟨a,e⟩ := (Bool.and_eq_true _ _).mp v
      have fill := (filledTest_iff _ _ _).mp a
      obtain ⟨ok,len⟩ := (pass_iff _ _ _ _ _).mp e
      have reach : Reach (ordinary β) A := ⟨w,ok⟩
      have exactK := h A fill reach
      have opt := (exactK.optimal ok).mpr (Nat.le_antisymm len (exactK.2 _ ok))
      exact .inr ((startsTest_iff _ _).mpr ((all _ fill reach).2 _ opt))
    left
    change (!(filledTest p q A && Pass β L A K u))=true
    cases e : filledTest p q A && Pass β L A K u
    · rfl
    exact False.elim (v e)
  intro all A fill reach
  refine ⟨reach,?_⟩
  intro w opt
  have bound : w.length≤L := opt.2.threshold.mp (cap _ reach)
  let u := writePath β L w
  have decode : unpackPath β L u=w := unpack_correct _ _ _ bound
  have good : Pass β L A K u=true := by
    rw [pass_iff,decode]
    exact ⟨opt.1,Nat.le_of_eq (opt.2.unique (h _ fill reach))⟩
  have result := all (cat ((boardCode β).write A) u)
  have valid := (filledTest_iff _ _ _).mpr fill
  simpa [fixedTest,Codec.correct,valid,good,decode,startsTest_iff] using result

def eitherKnown (β : Pos n) (L K : Nat) (p q : Board n)
    (pair : Bits (ChallengeSize n L+ChallengeSize n L)) : Bool :=
  let k := ChallengeSize n L
  fixedTest β L K p q false (headPart k k pair) ||
    fixedTest β L K p q true (tailPart k k pair)

theorem any_fixed (cap : Cap (ordinary β) L) (h : Level β (Filled p q) K) :
    (∃ i, CommonMust β (Filled p q) i) ↔ ∀ c, eitherKnown β L K p q c=true := by
  constructor
  · rintro ⟨i,t⟩ c
    have yes := (fixed_bits cap h i).mp t
    cases i
    · exact (Bool.or_eq_true _ _).mpr (.inl (yes _))
    exact (Bool.or_eq_true _ _).mpr (.inr (yes _))
  intro test
  by_cases e : ∀ c, fixedTest β L K p q false c=true
  · exact ⟨false,(fixed_bits cap h _).mpr e⟩
  obtain ⟨x,no⟩ := Classical.not_forall.mp e
  refine ⟨true,(fixed_bits cap h _).mpr ?_⟩
  intro y
  have ok := test (cat x y)
  simp only [eitherKnown,cat_head,cat_tail,Bool.or_eq_true] at ok
  exact ok.resolve_left no

#print axioms same_test
#print axioms fixed_bits
#print axioms any_fixed

theorem known_upper (h : Level β (Filled p q) K) (one : Unanimous β (Filled p q)) (i : Bool) :
    let L := Sync.limit n
    (Common β (Filled p q) i ↔ ∀ c, fixedTest β L K p q i c=true) ∧
    (CommonMust β (Filled p q) i ↔ ∀ c, fixedTest β L K p q i c=true) ∧
    ((∃ j, Common β (Filled p q) j) ↔ ∀ c, eitherKnown β L K p q c=true) ∧
    ((∃ j, CommonMust β (Filled p q) j) ↔ ∀ c, eitherKnown β L K p q c=true) := by
  have cap := (Sync.all_caps β).1
  exact ⟨(same_test cap one _).trans (fixed_bits cap h _),fixed_bits cap h _,
    (exists_congr (same_test cap one)).trans (any_fixed cap h),any_fixed cap h⟩

def fuse (f : Form (Fin m)) : Form (PuzzleLogic.Raw (m+1) 0) :=
  equal (atom none) (yes (atom (some (.inl (rightIdx m 0))))
    (f.rename (fun j => some (.inl (leftIdx 1 j)))))

def flag (f : Form (Fin m)) (w : Bits (m+1)) :=
  tailPart m 1 w 0 && eval (headPart m 1 w) f

theorem fused (f : Form (Fin m)) (w : Bits (m+1)) (i : Bool) (v : Bits 0) :
    Directed (fuse f) w (i,v) ↔ i=flag f w := by
  simp only [Directed,fuse,flag,eval_equal,eval_yes,eval_atom,rename_eval,beq_iff_eq,
    rawInput,Logic.put,labels,leftVal,stitch,headPart,tailPart]
  rfl

theorem fuse_size (f : Form (Fin m)) : (fuse f).size=f.size+4 := by
  simp only [fuse,Form.size,equal,yes,rename_size]
  omega

def Void (f : Form (Fin m)) := ¬∃ x, eval x f=true

theorem flag_all (f : Form (Fin m)) (i : Bool) :
    (∀ w, flag f w=i) ↔ i=false ∧ Void f := by
  constructor
  · intro all
    have b := all (cat (zeros m) zero1)
    simp only [flag,zero1,bit,cat_tail,Bool.false_and] at b
    refine ⟨b.symm,?_⟩
    rintro ⟨x,sat⟩
    have t := all (cat x one1)
    rw [←b] at t
    simp [flag,cat_tail,one1,bit,sat] at t
  rintro ⟨rfl,no⟩ w
  have bad : eval (headPart m 1 w) f=false :=
    Bool.eq_false_iff.mpr (fun sat => no ⟨_,sat⟩)
  simp [flag,bad]

#print axioms known_upper
#print axioms fused
#print axioms fuse_size
#print axioms flag_all


variable {g : Form (Fin m)} {d : Panel (m+1)}

theorem base_choice (g : Form (Fin m)) (w : Bits (m+1)) :
    Directed (fuse g) w (flag g w,zeros 0) := (fused _ _ _ _).mpr rfl

theorem always (g : Form (Fin m)) (w : Bits (m+1)) : ∃ v, Directed (fuse g) w v :=
  ⟨_,base_choice g w⟩

theorem sure (h : Oriented d (Directed (fuse g)) Prod.fst) :
    Unanimous d.blank (boards d) := by
  intro A fill _
  obtain ⟨w,rfl⟩ := h.complete.cube.onto A fill
  refine ⟨flag g w,(h.must ⟨w,always g w⟩ _ _).mpr ?_⟩
  rintro z ⟨i,v⟩ opt
  have low := opt.2 _ _ (base_choice g w)
  rw [ham_refl] at low
  have e := ham_zero.mp (Nat.eq_zero_of_le_zero low)
  subst z
  exact (fused _ _ _ _).mp opt.1

theorem all_sides (h : Oriented d (Directed (fuse g)) Prod.fst) (i : Bool) :
    Common d.blank (boards d) i ↔ i=false ∧ Void g := by
  rw [h.common (always g),←flag_all]
  constructor
  · intro ans w
    obtain ⟨⟨a,b⟩,ok,eq⟩ := ans w
    exact ((fused _ _ _ _).mp ok).symm.trans eq
  intro way w
  exact ⟨_,base_choice _ _,way w⟩

def fixed (g : Form (Fin m)) := Grid.save (Grid.direct (fuse g))

theorem known_lower (g : Form (Fin m)) :
    let o := fixed g
    o.n≤degreeFive (m+1) 0 (g.size+4) ∧ o.Legal (m+1) ∧
    (∀ A, o.fill A → Exact o.rule A o.K) ∧ Unanimous o.blank o.fill ∧
    (∀ i, (Common o.blank o.fill i ↔ i=false ∧ Void g) ∧
      (CommonMust o.blank o.fill i ↔ i=false ∧ Void g)) ∧
    ((∃ i, Common o.blank o.fill i) ↔ Void g) ∧
    ((∃ i, CommonMust o.blank o.fill i) ↔ Void g) := by
  let D := Grid.direct (fuse g)
  have h : Oriented D (Directed (fuse g)) Prod.fst := (direct_ok _).2
  have one := sure h
  have spec (i : Bool) := (same_test (Sync.all_caps D.blank).1 one i).symm.trans (all_sides h i)
  refine ⟨Census.direct_bounded _ _ _ (Nat.le_refl _) (Nat.le_of_eq (fuse_size g)),
    h.complete.saved,?_⟩
  dsimp only [fixed]
  rw [fill_eq]
  exact ⟨fun _ fill => h.equal_length (always g) fill,one,fun i => ⟨all_sides h i,spec i⟩,
    ⟨fun ⟨i,c⟩ => ((all_sides h i).mp c).2,
      fun no => ⟨false,(all_sides h false).mpr ⟨rfl,no⟩⟩⟩,
    ⟨fun ⟨i,c⟩ => ((spec i).mp c).2,fun no => ⟨false,(spec false).mpr ⟨rfl,no⟩⟩⟩⟩

#print axioms sure
#print axioms all_sides
#print axioms fixed
#print axioms known_lower

end Grid.Duo
