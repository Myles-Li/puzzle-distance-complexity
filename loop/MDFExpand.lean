-- SPDX-License-Identifier: MIT
-- 紧贴外线定义的调用展开。先跳到子程序，返回输入 IR 后回到原主通道。
import MDFTable
namespace MDFlow
open MDScene DirectedTRVB Port
variable {T C : Type} {ρ : T → Bool} {D : Program T C}
  {raw word : List (Port T C)}

inductive Expansion (D : Program T C) (ρ : T → Bool) :
    List (Port T C) → List (Port T C) → Prop where
  | nil : Expansion D ρ [] []
  | quiet {i raw word} (eq : out ρ i=i) (more : Expansion D ρ raw word) :
      Expansion D ρ (i::raw) (i::word)
  | take {t child raw word} (body : Expansion D ρ (D.code (some t)) child)
      (more : Expansion D ρ raw word) :
      Expansion D ρ (tap t (ρ t)::raw) (tap t (ρ t)::(child++back t::word))

def lineOK (w : Wire T C) (p : Base T C) (xs : List (Port T C)) (q : Base T C) :=
  ∀ i j, (i,j)∈links p (xs.map some) q → w i=j

theorem lineOK.cons {w : Wire T C} {p q : Base T C} {i : Port T C}
    (h : lineOK w p (i::raw) q) :
    w p=some i ∧ lineOK w (some i) raw q := by
  refine ⟨h _ _ (List.mem_cons_self _ _),fun a b m => h _ _ (List.mem_cons_of_mem _ m)⟩

def Through (w : Wire T C) (ρ : T → Bool) (p : Base T C) (xs : List (Port T C))
    (q : Base T C) := ∃ r, Follows w ρ p xs r ∧ w r=q

variable [DecidableEq T] [DecidableEq C]

theorem Partition.line (d : Partition D) (k : Option T) :
    lineOK D.wire (marker k) (D.code k) (marker k) :=
  fun _ _ h => (d.edge h).1

theorem Expansion.through (e : Expansion D ρ raw word) (d : Partition D)
    {p q : Base T C} (l : lineOK D.wire p raw q) : Through D.wire ρ p word q := by
  induction e generalizing p q with
  | nil => exact ⟨p,.done,l _ _ (List.mem_cons_self _ _)⟩
  | quiet eq _ ih =>
    obtain ⟨r,t,h⟩ := ih l.cons.2
    refine ⟨r,.step l.cons.1 ?_,h⟩
    rw [eq]
    exact t
  | @take t child raw word _ _ sub tail =>
    obtain ⟨a,z,f⟩ := sub (d.line (some t))
    obtain ⟨b,y,g⟩ := tail l.cons.2
    refine ⟨b,.step l.cons.1 ?_,g⟩
    simp only [out,if_pos rfl]
    exact z.cat (.step f y)

theorem Expansion.route (e : Expansion D ρ (D.code none) word) (d : Partition D) :
    Route D.wire ρ word := e.through d (d.line none)

-- 有界深度递归程序，有意不使用无限递归或不经证明的终止求值。
def Depth (D : Program T C) : Nat → List (Port T C) → Prop
  | 0, xs => ∀ i, i∈xs → ∃ c b, i=clock c b
  | n+1, xs => ∀ i, i∈xs → (∃ c b, i=clock c b) ∨
      ∃ t b, i=tap t b ∧ Depth D n (D.code (some t))

def chunk (ρ : T → Bool) (f : T → List (Port T C)) : Port T C → List (Port T C)
  | tap t b => if ρ t=b then tap t b::(f t++[back t]) else [tap t b]
  | i => [i]

def emit (D : Program T C) (ρ : T → Bool) : Nat → List (Port T C) → List (Port T C)
  | 0, xs => xs
  | n+1, xs => gather (chunk ρ (fun t => emit D ρ n (D.code (some t)))) xs

theorem emit_cat (D : Program T C) (ρ : T → Bool) (n : Nat) (a b : List (Port T C)) :
    emit D ρ n (a++b)=emit D ρ n a++emit D ρ n b := by
  cases n with
  | zero => rfl
  | succ n =>
    induction a with
    | nil => rfl
    | cons i a ih =>
      rw [List.cons_append]
      simp only [emit,gather,List.append_assoc] at ih ⊢
      rw [ih]

theorem Depth.run {n : Nat} (h : Depth D n raw) (ρ : T → Bool) :
    Expansion D ρ raw (emit D ρ n raw) := by
  induction n generalizing raw with
  | zero =>
    induction raw with
    | nil => exact .nil
    | cons p ps ih =>
      obtain ⟨c,b,e⟩ := h _ (List.mem_cons_self _ _)
      subst p
      exact .quiet rfl (ih (fun i m => h i (List.mem_cons_of_mem _ m)))
  | succ n sub =>
    induction raw with
    | nil => exact .nil
    | cons p ps ih =>
      have tail := ih (fun i m => h i (List.mem_cons_of_mem _ m))
      rcases h _ (List.mem_cons_self _ _) with ⟨c,b,e⟩|⟨t,b,e,y⟩
      · subst p; exact .quiet rfl tail
      subst p
      simp only [emit,gather,chunk]
      by_cases e : ρ t=b
      · subst b
        rw [if_pos rfl,List.cons_append,List.append_assoc]
        exact .take (sub y) tail
      · rw [if_neg e]
        exact .quiet (by simp [out,e]) tail

#print axioms Expansion.route
#print axioms Depth.run
end MDFlow
