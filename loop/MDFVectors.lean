-- SPDX-License-Identifier: MIT
-- 不重复地枚举支撑限制在给定顶点表内的零一函数，并用逐边测试过滤。
import MDFBits
import MDFCount
namespace MDFlow.Bip
open DirectedTRVB
variable {A B : Type}

theorem Card.unique {P : A → Prop} {m n : Nat} (a : Card P m) (b : Card P n) : m=n := by
  obtain ⟨xs,h,p,rfl⟩ := a
  obtain ⟨ys,k,q,rfl⟩ := b
  exact Nat.le_antisymm (distinct_le h (fun i s => (q i).mpr ((p i).mp s)))
    (distinct_le k (fun i s => (p i).mpr ((q i).mp s)))

def pairs (v : Enum A) (w : Enum B) : Enum (A × B) where
  seq := gather (fun x => w.seq.map (Prod.mk x)) v.seq
  every p := mem_gather.mpr ⟨p.1,v.every _,List.mem_map.mpr ⟨p.2,w.every _,rfl⟩⟩
  clean := apart_gather v.clean (fun x => some x.1)
    (fun _ => apart_image w.clean (fun _ _ h => (Prod.mk.inj h).2))
    (by intro x p m;obtain ⟨_,_,rfl⟩ := List.mem_map.mp m;rfl)

theorem pairs_len (v : Enum A) (w : Enum B) :
    (pairs v w).seq.length=w.seq.length*v.seq.length :=
  len_gather _ (fun _ => List.length_map _ _)

variable [DecidableEq A]

def patch (x : A) (b : Bool) (f : A → Bool) (i : A) : Bool := if i=x then b else f i

def bits : List A → List (A → Bool)
  | [] => [fun _ => false]
  | x::xs => (bits xs).map (patch x false) ++ (bits xs).map (patch x true)

theorem bits_len (xs : List A) : (bits xs).length=2^xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [bits,List.length_append,List.length_map,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem off {xs : List A} {f : A → Bool} (m : f∈bits xs) (i : A) (h : i∉xs) : f i=false := by
  induction xs generalizing f with
  | nil =>
    have e : f=(fun _ => false) := by simpa [bits] using m
    rw [e]
  | cons x xs ih =>
    have k : i≠x := fun eq => h (List.mem_cons.mpr (.inl eq))
    have w : i∉xs := fun a => h (List.mem_cons_of_mem x a)
    rw [bits,mem_plus,List.mem_map,List.mem_map] at m
    rcases m with ⟨g,a,rfl⟩|⟨g,a,rfl⟩ <;> rw [patch,if_neg k] <;> exact ih a w

theorem on_bits {xs : List A} {f : A → Bool} (h : ∀ i,i∉xs → f i=false) : f∈bits xs := by
  induction xs generalizing f with
  | nil =>
    have e : f=(fun _ => false) := funext (fun i => h i (by simp))
    simp [e,bits]
  | cons x xs ih =>
    let g := patch x false f
    have a : g∈bits xs := by
      apply ih
      intro i m
      by_cases k : i=x
      · simp [g,patch,k]
      rw [show g i=f i by simp [g,patch,k]]
      exact h i (by simp [k,m])
    have t : patch x (f x) g=f := by
      funext i
      by_cases e : i=x <;> simp [e,patch,g]
    rw [bits,mem_plus,List.mem_map,List.mem_map]
    cases b : f x
    · rw [b] at t; exact .inl ⟨g,a,t⟩
    · rw [b] at t; exact .inr ⟨g,a,t⟩

theorem bits_apart {xs : List A} (d : Apart xs) : Apart (bits xs) := by
  induction xs with
  | nil => simp [bits,Apart]
  | cons x xs ih =>
    have c (b : Bool) : Apart ((bits xs).map (patch x b)) := by
      apply match_image (ih d.2)
      intro f a g k q
      funext i
      by_cases m : i=x
      · subst i
        rw [off a _ d.1,off k _ d.1]
      have e := congrFun q i
      simpa [patch,m] using e
    refine apart_join (c false) (c true) ?_
    intro f m n
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,_,e⟩ := List.mem_map.mp n
    have t := congrFun e x
    simp [patch] at t

def allBits (e : Enum A) : Enum (A → Bool) where
  seq := bits e.seq
  every := fun _ => on_bits (fun i h => False.elim (h (e.every i)))
  clean := bits_apart e.clean

variable {L R E : Type} (G : Graph L R E)

def validSet (s : Set L R) : Bool :=
  G.edges.seq.all (fun e => (!s.1 (G.fst e)) || (!s.2 (G.snd e)))

theorem validSet_iff (s : Set L R) : validSet G s=true ↔ IsSet G s := by
  simp [validSet,List.all_eq_true,IsSet,G.edges.every,Bool.or_eq_true]

variable [DecidableEq L] [DecidableEq R]

def allSets := pairs (allBits G.left) (allBits G.right)
def independent := (allSets G).seq.filter (validSet G)
def number := (independent G).length

theorem independent_card : Card (IsSet G) (number G) := by
  refine ⟨independent G,apart_keep (allSets G).clean _,?_,rfl⟩
  intro s
  simp [independent,List.mem_filter,(allSets G).every,validSet_iff]

#print axioms Card.unique
#print axioms bits_apart
#print axioms independent_card
end MDFlow.Bip
