-- 用无重有限列表定义性质的精确基数。求和、等大纤维乘法和单射像都给出列表证据。
import LoopAllStarts
namespace LoopLock.Counting
open LoopLock.Network
variable {α β : Type} {A : α → Prop} {B : β → Prop} {m k : Nat}

def Counts (A : α → Prop) (m : Nat) : Prop :=
  ∃ xs, Enumeration A xs ∧ xs.length=m

theorem Counts.replace {C : α → Prop} (h : Counts A m) (equiv : ∀ x, A x ↔ C x) :
    Counts C m := by
  obtain ⟨xs,h,e⟩ := h
  exact ⟨xs,⟨h.diff,fun x => (h.mem x).trans (equiv x)⟩,e⟩

theorem Counts.empty (A : α → Prop) (h : ∀ x, ¬ A x) : Counts A 0 :=
  ⟨[],⟨True.intro,fun x => by simp [h x]⟩,rfl⟩

theorem Counts.single (x : α) : Counts (fun a => a=x) 1 :=
  ⟨[x],⟨by simp [uniq],fun y => by simp⟩,rfl⟩

theorem Counts.add {D : α → Prop} (h : Counts A m) (g : Counts D k)
    (sep : ∀ x, A x → ¬ D x) : Counts (fun x => A x ∨ D x) (m+k) := by
  obtain ⟨xs,h,e⟩ := h
  obtain ⟨ys,g,f⟩ := g
  refine ⟨xs++ys,⟨uniq_cat.mpr ⟨h.diff,g.diff,?_⟩,?_⟩,by rw [List.length_append,e,f]⟩
  · exact fun x a b => sep x ((h.mem x).mp a) ((g.mem x).mp b)
  · intro x; rw [mem_cat,h.mem,g.mem]

theorem Counts.union {P : α → β → Prop} (h : Counts A m)
    (g : ∀ i, A i → Counts (P i) k)
    (disjoint : ∀ i j y, A i → A j → P i y → P j y → i=j) :
    Counts (fun y => ∃ i, A i ∧ P i y) (m*k) := by
  obtain ⟨xs,u,rfl⟩ := h
  induction xs generalizing A with
  | nil =>
    rw [List.length_nil,Nat.zero_mul]
    apply Counts.empty
    rintro y ⟨i,a,_⟩
    exact List.not_mem_nil _ ((u.mem i).mpr a)
  | cons i xs ih =>
    let D := fun a => a ∈ xs
    have p : A i := (u.mem i).mp (List.mem_cons_self _ _)
    have sub : ∀ a, D a → A a := fun a d => (u.mem a).mp (List.mem_cons.mpr (Or.inr d))
    have e : Enumeration D xs := ⟨u.diff.2,fun _ => Iff.rfl⟩
    have t := ih (A:=D) (fun j b => g j (sub j b))
      (fun j l y a b => disjoint j l y (sub _ a) (sub _ b)) e
    have sep : ∀ y, P i y → ¬ ∃ j, D j ∧ P j y := by
      rintro y a ⟨j,b,c⟩
      have q := disjoint i j y p (sub _ b) a c
      subst j
      exact u.diff.1 b
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply ((g i p).add t sep).replace
    intro y
    constructor
    · rintro (a|⟨j,b,c⟩)
      · exact ⟨i,p,a⟩
      · exact ⟨j,sub _ b,c⟩
    · rintro ⟨j,b,c⟩
      rcases List.mem_cons.mp ((u.mem j).mpr b) with rfl|d
      · exact Or.inl c
      · exact Or.inr ⟨j,d,c⟩

theorem Counts.image (h : Counts A m) (f : α → β)
    (inj : ∀ i j, A i → A j → f i=f j → i=j) :
    Counts (fun y => ∃ i, A i ∧ y=f i) m := by
  have z := h.union (P:=fun i y => y=f i) (fun i _ => Counts.single (f i))
    (fun i j _ p q e d => inj i j p q (e.symm.trans d))
  rw [Nat.mul_one] at z
  exact z

theorem Counts.combine {γ : Type} {f : α → β → γ} (h : Counts A m) (g : Counts B k)
    (inj : ∀ i j x y, A i → A j → B x → B y → f i x=f j y → i=j ∧ x=y) :
    Counts (fun w => ∃ i, A i ∧ ∃ x, B x ∧ w=f i x) (m*k) := by
  apply h.union
  · exact fun i a => g.image (f i) (fun x y b c e => (inj i i x y a a b c e).2)
  · rintro i j _ a b ⟨x,m,rfl⟩ ⟨y,n,e⟩
    exact (inj i j x y a b m n e).1

theorem by_members {xs : List Int} (u : distinct xs) : Counts (fun i => i ∈ xs) xs.length := by
  refine ⟨xs,⟨?_,fun _ => Iff.rfl⟩,rfl⟩
  induction xs with
  | nil => exact True.intro
  | cons i xs ih => exact ⟨u.1,ih u.2⟩

end LoopLock.Counting

namespace LoopLock.Counting
open LoopLock.Network LoopLock.Compare
variable {α : Type} {A : α → Prop} {m k : Nat}

theorem Counts.unique (h : Counts A m) (g : Counts A k) : m=k := by
  letI : DecidableEq α := Classical.typeDecidableEq _
  obtain ⟨xs,u,rfl⟩ := h
  obtain ⟨ys,v,rfl⟩ := g
  have z := (code_order u v).len (code_diff u.diff (fun _ t => t))
  simpa using z.symm

theorem Counts.subset (h : Counts A m) (B : α → Prop) : ∃ k, Counts (fun i => A i ∧ B i) k := by
  obtain ⟨xs,u,l⟩ := h
  clear l
  induction xs generalizing A with
  | nil =>
    refine ⟨0,Counts.empty _ ?_⟩
    exact fun i a => List.not_mem_nil i ((u.mem i).mpr a.1)
  | cons i xs ih =>
    obtain ⟨k,t⟩ := ih (A:=fun j => j∈xs) ⟨u.diff.2,fun _ => Iff.rfl⟩
    by_cases a : B i
    · have z := (Counts.single i).add t (by rintro j rfl h; exact u.diff.1 h.1)
      refine ⟨_,z.replace ?_⟩
      intro j
      rw [←u.mem,List.mem_cons]
      exact ⟨fun p => p.elim (fun e => ⟨Or.inl e,e.symm ▸ a⟩) (fun b => ⟨Or.inr b.1,b.2⟩),
        fun b => b.1.elim Or.inl (fun q => Or.inr ⟨q,b.2⟩)⟩
    · refine ⟨k,t.replace ?_⟩
      intro j
      rw [←u.mem,List.mem_cons]
      exact ⟨fun p => ⟨Or.inr p.1,p.2⟩,
        fun p => ⟨p.1.resolve_left (fun e => a (e ▸ p.2)),p.2⟩⟩

def fact : Nat → Nat
  | 0 => 1
  | m+1 => (m+1)*fact m

theorem head_cut {xs : List Int} (d : distinct xs) {i : Int} (m : i∈xs)
    (ys : List Int) : Order xs (i::ys) ↔ Order (cut i xs) ys := by
  constructor
  · intro t
    refine ⟨t.diff.2,?_⟩
    intro j
    rw [cut_mem d,←t.members,List.mem_cons]
    exact ⟨fun h => ⟨Or.inr h,fun e => t.diff.1 (e ▸ h)⟩,
      fun h => h.1.resolve_left h.2⟩
  · intro t
    refine ⟨⟨fun h => ((cut_mem d).mp ((t.members i).mp h)).2 rfl,t.diff⟩,?_⟩
    intro j
    rw [List.mem_cons,t.members,cut_mem d]
    constructor
    · exact fun h => h.elim (fun e => e.symm ▸ m) And.left
    · intro h
      by_cases e : j=i
      · exact Or.inl e
      · exact Or.inr ⟨h,e⟩

theorem perm_size_aux (k : Nat) (xs : List Int) (d : distinct xs) (len : xs.length=k) :
    Counts (Order xs) (fact k) := by
  induction k generalizing xs with
  | zero =>
    apply (Counts.single ([] : List Int)).replace
    intro ys
    have z : xs=[] := List.eq_nil_of_length_eq_zero len
    constructor
    · rintro rfl
      rw [z]
      exact order_self True.intro
    · intro t
      exact List.eq_nil_of_length_eq_zero ((t.len d).trans len)
  | succ k ih =>
    have sel := by_members d
    rw [len] at sel
    have fiber : ∀ i, i∈xs → Counts (fun ys => ∃ tail, Order (cut i xs) tail ∧ ys=i::tail) (fact k) := by
      intro i m
      have sd := cut_diff d i
      have l := ((head_cut d m (cut i xs)).mpr (order_self sd)).len d
      rw [List.length_cons] at l
      exact (ih _ sd (by omega)).image (List.cons i) (by simp)
    rw [fact]
    have t := sel.union (P:=fun i ys => ∃ tail, Order (cut i xs) tail ∧ ys=i::tail) fiber
      (by rintro i j _ _ _ ⟨a,_,rfl⟩ ⟨b,_,e⟩; exact (List.cons.inj e).1)
    apply t.replace
    intro ys
    constructor
    · rintro ⟨i,m,tail,a,rfl⟩
      exact (head_cut d m tail).mpr a
    · intro o
      cases ys with
      | nil =>
        have u := o.len d
        rw [List.length_nil] at u
        omega
      | cons i tail =>
        have m := (o.members i).mp (List.mem_cons_self _ _)
        exact ⟨i,m,tail,(head_cut d m tail).mp o,rfl⟩

theorem perm_size {xs : List Int} (d : distinct xs) : Counts (Order xs) (fact xs.length) :=
  perm_size_aux _ xs d rfl

#print axioms Counts.unique
#print axioms perm_size
end LoopLock.Counting
