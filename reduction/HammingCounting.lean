-- SPDX-License-Identifier: MIT
import HammingLists

/-! 每个命令串恰算一张盘。显式去重枚举并证明计数不依赖枚举次序。 -/
namespace PuzzleLogic
open SwitchCost

variable {A B P W Y : Type} {s K : Nat}

def Simple : List A → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Simple xs

theorem in_join {x : A} {u v : List A} : x ∈ u++v ↔ x ∈ u ∨ x ∈ v := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem Simple.join {u v : List A} (a : Simple u) (b : Simple v)
    (disjoint : ∀ x, x ∈ u → x ∉ v) : Simple (u++v) := by
  induction u with
  | nil => exact b
  | cons x xs ih =>
    rw [Simple] at a
    rw [List.cons_append,Simple]
    have n := disjoint x (by simp)
    exact ⟨fun h => Or.elim (in_join.mp h) a.1 n,
      ih a.2 (fun z m => disjoint z (by simp [m]))⟩

theorem Simple.map {u : List A} (a : Simple u) (f : A → B)
    (one : ∀ x y, f x=f y → x=y) : Simple (u.map f) := by
  induction u with
  | nil => trivial
  | cons x xs ih =>
    rw [Simple] at a
    rw [List.map_cons,Simple]
    refine ⟨?_,ih a.2⟩
    intro m
    obtain ⟨y,t,e⟩ := List.mem_map.mp m
    exact a.1 ((one y x e) ▸ t)

theorem omit {x : A} {u : List A} (mem : x ∈ u) :
    ∃ v : List A, v.length+1=u.length ∧ ∀ y, y ≠ x → y ∈ u → y ∈ v := by
  induction u with
  | nil => cases mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with e | h
    · subst a
      exact ⟨xs,rfl,fun y ne t => (List.mem_cons.mp t).resolve_left ne⟩
    obtain ⟨v,l,ok⟩ := ih h
    refine ⟨a::v,by simp [l],?_⟩
    intro y ne t
    exact List.mem_cons.mpr ((List.mem_cons.mp t).imp id (ok y ne))

theorem Simple.shorter {u v : List A} (a : Simple u)
    (inside : ∀ x, x ∈ u → x ∈ v) : u.length ≤ v.length := by
  induction u generalizing v with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [Simple] at a
    obtain ⟨w,l,t⟩ := omit (inside x (by simp))
    have incl (y : A) (m : y ∈ xs) : y ∈ w :=
      t y (fun e => a.1 (e ▸ m)) (inside y (by simp [m]))
    have := ih a.2 incl
    rw [List.length_cons]
    omega

def Lists (C : A → Prop) (xs : List A) := Simple xs ∧ ∀ x, x ∈ xs ↔ C x
def Number (C : A → Prop) (k : Nat) := ∃ xs, Lists C xs ∧ xs.length=k

theorem Number.unique {C : A → Prop} {i j : Nat} (a : Number C i) (b : Number C j) : i=j := by
  obtain ⟨u,⟨s,h⟩,rfl⟩ := a
  obtain ⟨v,⟨t,g⟩,rfl⟩ := b
  exact Nat.le_antisymm (s.shorter (fun x m => (g x).mpr ((h x).mp m)))
    (t.shorter (fun x m => (h x).mpr ((g x).mp m)))

def consBit (b : Bool) (x : Bits s) : Bits (s+1) := Fin.cases b x

@[simp] theorem consBit_head (b : Bool) (x : Bits s) : consBit b x 0=b := rfl
@[simp] theorem consBit_tail (b : Bool) (x : Bits s) (i : Fin s) :
    consBit b x i.succ=x i := by simp [consBit]

theorem consBit_one (b : Bool) (x y : Bits s) (h : consBit b x=consBit b y) : x=y := by
  funext i
  simpa using congrFun h i.succ

def words : (s : Nat) → List (Bits s)
  | 0 => [zeros 0]
  | n+1 => (words n).map (consBit false) ++ (words n).map (consBit true)

theorem words_list (n : Nat) : Lists (fun _ => True) (words n) := by
  induction n with
  | zero =>
    refine ⟨by simp [words,Simple],?_⟩
    intro x
    have eq : x=zeros 0 := funext fun i => Fin.elim0 i
    simp [words,eq]
  | succ n ih =>
    rw [words]
    constructor
    · refine Simple.join (ih.1.map _ (consBit_one _)) (ih.1.map _ (consBit_one _)) ?_
      intro x a b
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨z,_,e⟩ := List.mem_map.mp b
      have t := congrFun e 0
      contradiction
    intro x
    refine ⟨fun _ => trivial,fun _ => ?_⟩
    have eq : consBit (x 0) (fun i => x i.succ)=x := by
      funext i
      exact Fin.cases rfl (fun j => by simp) i
    have mem := (ih.2 (fun i => x i.succ)).mpr trivial
    cases e : x 0
    · rw [e] at eq
      exact in_join.mpr (Or.inl (List.mem_map.mpr ⟨_,mem,eq⟩))
    · rw [e] at eq
      exact in_join.mpr (Or.inr (List.mem_map.mpr ⟨_,mem,eq⟩))

theorem words_size (n : Nat) : (words n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ,Nat.mul_two]

theorem Simple.keep {xs : List A} (a : Simple xs) (test : A → Bool) :
    Simple (xs.filter test) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Simple] at a
    cases e : test x
    · simpa [e] using ih a.2
    have u : x ∉ xs.filter test := fun h => a.1 (List.mem_filter.mp h).1
    simpa [e,Simple,u] using ih a.2

theorem bitsHaveNumber (H : Bits s → Prop) : ∃ k, Number H k := by
  let test := fun x => @decide (H x) (Classical.propDecidable _)
  refine ⟨_,(words s).filter test,⟨(words_list s).1.keep _,?_⟩,rfl⟩
  intro x
  rw [List.mem_filter,(words_list s).2]
  simp [test]

theorem Cube.countAll {b : Bits s → P} {C : P → Prop} (h : Cube b C) :
    Number C (2^s) := by
  refine ⟨(words s).map b,⟨(words_list s).1.map b h.one,?_⟩,by simp [words_size]⟩
  intro p
  constructor
  · intro m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
    exact h.ok x
  · intro a
    obtain ⟨x,rfl⟩ := h.onto _ a
    exact List.mem_map.mpr ⟨x,((words_list s).2 x).mpr trivial,rfl⟩

theorem Cube.parsimonious {b : Bits s → P} {C : P → Prop} (h : Cube b C)
    {H : Bits s → Prop} {T : P → Prop} (iffAt : ∀ x, T (b x) ↔ H x) (k : Nat) :
    Number (fun p => C p ∧ T p) k ↔ Number H k := by
  have transport {j : Nat} (u : Number H j) : Number (fun p => C p ∧ T p) j := by
    obtain ⟨xs,⟨distinct,all⟩,rfl⟩ := u
    refine ⟨xs.map b,⟨distinct.map b h.one,?_⟩,by simp⟩
    intro p
    constructor
    · intro m
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      exact ⟨h.ok x,(iffAt x).mpr ((all x).mp mx)⟩
    rintro ⟨t,ok⟩
    obtain ⟨x,rfl⟩ := h.onto p t
    exact List.mem_map.mpr ⟨x,(all x).mpr ((iffAt x).mp ok),rfl⟩
  refine ⟨?_,transport⟩
  intro a
  obtain ⟨j,hj⟩ := bitsHaveNumber H
  exact (Number.unique (transport hj) a) ▸ hj

-- 最后一位的保底分支。此处没有把辅助赋值或解串加入盘面的计数。
variable {r : Rules P W} {R : Bits s → Y → Prop} {b : Bits (s+1) → P}

def safe (R : Bits s → Y → Prop) (q : Bits (s+1)) (y : Y) :=
  tailPart s 1 q 0=true ∨ R (headPart s 1 q) y

def cmd (x : Bits s) := cat x zero1

theorem safeFeasible (R : Bits s → Y → Prop) (y : Y) : Feasible (safe R) :=
  ⟨cat (zeros s) one1,y,Or.inl (by rw [cat_tail]; rfl)⟩

theorem safeThreshold (a : Embed r (safe R) K b) (dummy : Y) (x : Bits s) :
    Within r (b (cmd x)) K ↔ ∃ y, R x y := by
  rw [a.atBase (safeFeasible R dummy)]
  simp [cmd,safe,zero1,bit]

theorem safeCap (a : Embed r (safe R) K b) (dummy : Y) (x : Bits s) :
    Within r (b (cmd x)) (K+2) := by
  obtain ⟨w,v,e⟩ := a.make (cmd x) (cat x one1) dummy (Or.inl (by rw [cat_tail]; rfl))
  rw [cmd,distance_cat,ham_refl] at e
  exact ⟨w,v,Nat.le_of_eq e⟩

theorem safeExact (a : Embed r (safe R) K b) (dummy : Y) (x : Bits s) :
    (Exact r (b (cmd x)) K ↔ ∃ y, R x y) ∧
    (Exact r (b (cmd x)) (K+2) ↔ ¬∃ y, R x y) := by
  have nonempty := safeFeasible R dummy
  have t := safeThreshold a dummy x
  refine ⟨⟨fun h => t.mp h.1,fun h => ⟨t.mpr h,?_⟩⟩,?_⟩
  · intro w v
    obtain ⟨q,y,_,u⟩ := a.extract nonempty v
    omega
  constructor
  · intro e sat
    have := e.threshold.mp (t.mpr sat)
    omega
  · intro bad
    refine ⟨safeCap a dummy x,?_⟩
    intro w v
    obtain ⟨q,y,ok,u⟩ := a.extract nonempty v
    have ne : distance (cmd x) q ≠ 0 := by
      intro eq
      have turn := ham_zero.mp eq
      have yes := (a.atBase nonempty _).mpr (show ∃ y, safe R (cmd x) y from
        ⟨y,turn.symm ▸ ok⟩)
      exact bad (t.mp yes)
    omega

variable {C : P → Prop}

theorem safeWorst (a : Embed r (safe R) K b) (dummy : Y)
    (cube : Cube (fun x : Bits s => b (cmd x)) C) :
    (WorstLE r C K ↔ ∀ x, ∃ y, R x y) ∧
    (¬WorstLE r C K ↔ ∃ x, ∀ y, ¬R x y) := by
  have h : WorstLE r C K ↔ ∀ x, ∃ y, R x y := by
    constructor
    · intro yes x
      exact (safeThreshold a dummy x).mp
        (yes _ (cube.ok x) (a.reach (safeFeasible R dummy) _))
    intro yes p c _
    obtain ⟨x,rfl⟩ := cube.onto p c
    exact (safeThreshold a dummy x).mpr (yes x)
  exact ⟨h,by simp [h]⟩

theorem safeValues (a : Embed r (safe R) K b) (dummy : Y)
    (cube : Cube (fun x : Bits s => b (cmd x)) C) :
    (Worst r C K ↔ ∀ x, ∃ y, R x y) ∧
    (Worst r C (K+2) ↔ ∃ x, ∀ y, ¬R x y) := by
  obtain ⟨lo,hi⟩ := safeWorst a dummy cube
  have known (x : Bits s) := a.reach (safeFeasible R dummy) (cmd x)
  constructor
  · refine ⟨fun h => lo.mp h.1,?_⟩
    intro yes
    refine ⟨lo.mpr yes,?_⟩
    intro t small
    have e := (safeExact a dummy (zeros s)).1.mpr (yes _)
    exact e.threshold.mp (small _ (cube.ok _) (known _))
  refine ⟨fun h => hi.mp (fun k => by have := h.2 K k; omega),?_⟩
  rintro ⟨x,bad⟩
  constructor
  · intro p c _
    obtain ⟨z,rfl⟩ := cube.onto p c
    exact safeCap a dummy _
  intro t small
  have e := (safeExact a dummy x).2.mpr (fun ⟨y,h⟩ => bad y h)
  exact e.threshold.mp (small _ (cube.ok x) (known x))

theorem safeCounts (a : Embed r (safe R) K b) (dummy : Y)
    (cube : Cube (fun x : Bits s => b (cmd x)) C) (k : Nat) :
    (Number (fun p => C p ∧ Reach r p ∧ Within r p K) k ↔
      Number (fun x => ∃ y, R x y) k) ∧
    (Number (fun p => C p ∧ Reach r p ∧ ¬Within r p K) k ↔
      Number (fun x => ¬∃ y, R x y) k) := by
  have known (x : Bits s) := a.reach (safeFeasible R dummy) (cmd x)
  constructor
  · apply cube.parsimonious
    intro x
    exact and_iff_right (known x) |>.trans (safeThreshold a dummy x)
  apply cube.parsimonious
  intro x
  exact and_iff_right (known x) |>.trans (not_congr (safeThreshold a dummy x))

#print axioms Number.unique
#print axioms Cube.countAll
#print axioms Cube.parsimonious
#print axioms safeExact
#print axioms safeWorst
#print axioms safeValues
#print axioms safeCounts
end PuzzleLogic
