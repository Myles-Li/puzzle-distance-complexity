-- SPDX-License-Identifier: MIT
-- 完备枚举全部原线与实际交点。坐标相等蕴含交点名字相等。
import MDDraft
namespace MDGrid
open MDFlow DirectedTRVB
variable {A B T C : Type}

def tapList (t : T) : List (Pin T C) :=
  [some (.tap t false),some (.tap t true),some (.back t)]
def clkList (c : C) : List (Pin T C) :=
  [some (.clock c false),some (.clock c true)]

def pins (N : MDFlow.Net T C) : Enum (Pin T C) where
  seq := none :: (gather tapList N.taps.seq ++ gather clkList N.clocks.seq)
  every := by
    intro x
    rcases x with _ | (⟨t,b⟩|t|⟨c,b⟩)
    · exact List.mem_cons_self _ _
    · exact List.mem_cons_of_mem _ (mem_plus.mpr (.inl (mem_gather.mpr
        ⟨t,N.taps.every t,by cases b <;> simp [tapList]⟩)))
    · exact List.mem_cons_of_mem _ (mem_plus.mpr (.inl (mem_gather.mpr
        ⟨t,N.taps.every t,by simp [tapList]⟩)))
    exact List.mem_cons_of_mem _ (mem_plus.mpr (.inr (mem_gather.mpr
      ⟨c,N.clocks.every c,by cases b <;> simp [clkList]⟩)))
  clean := by
    refine ⟨by simp [mem_plus,mem_gather,tapList,clkList],apart_join ?_ ?_ ?_⟩
    · refine apart_gather N.taps.clean (fun z => match z with
        | some (.tap t _) | some (.back t) => some t
        | _ => none) (by intro; simp [tapList,Apart]) ?_
      intro t i m
      simp only [tapList,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> rfl

    · refine apart_gather N.clocks.clean (fun z => match z with
        | some (.clock c _) => some c
        | _ => none) (by intro; simp [clkList,Apart]) ?_
      intro t i m
      simp only [clkList,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl <;> rfl
    intro i m n
    obtain ⟨t,_,v⟩ := mem_gather.mp m
    obtain ⟨c,_,w⟩ := mem_gather.mp n
    simp only [tapList,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl <;> simp [clkList] at w

theorem pins_len (N : MDFlow.Net T C) :
    (pins N).seq.length = 3*N.taps.seq.length + 2*N.clocks.seq.length + 1 := by
  rw [pins,List.length_cons,List.length_append,
    len_gather (f:=tapList (C:=C)) (n:=3) _ (fun _ => rfl),
    len_gather (f:=clkList (T:=T)) (n:=2) _ (fun _ => rfl)]

theorem apartImg {f : A → B} {l : List A} (a : Apart l) (one : ∀ x y, f x=f y → x=y) :
    Apart (l.map f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    refine ⟨?_,ih a.2⟩
    intro bad
    obtain ⟨y,ym,eq⟩ := List.mem_map.mp bad
    exact a.1 (one y x eq ▸ ym)

def pair (a : Enum A) (b : Enum B) : Enum (A × B) where
  seq := gather (fun x => b.seq.map (Prod.mk x)) a.seq
  every z := mem_gather.mpr ⟨z.1,a.every _,List.mem_map.mpr ⟨z.2,b.every _,rfl⟩⟩
  clean := apart_gather a.clean (fun z => some z.1)
    (fun _ => apartImg b.clean (fun _ _ h => (Prod.mk.inj h).2))
    (by intro x z h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; rfl)

def tf : Enum Bool := ⟨[false,true],by intro i; cases i <;> simp,by simp [Apart]⟩

theorem pair_length (a : Enum A) (b : Enum B) :
    (pair a b).seq.length = b.seq.length*a.seq.length :=
  len_gather _ (fun _ => List.length_map _ _)

def takeGood (P : A → Prop) [DecidablePred P] : List A → List (Subtype P)
  | [] => []
  | a::as => if h : P a then ⟨a,h⟩::takeGood P as else takeGood P as

theorem good_spec (P : A → Prop) [DecidablePred P] (l : List A) (x : Subtype P) :
    x ∈ takeGood P l ↔ x.val ∈ l := by
  induction l with
  | nil => simp [takeGood]
  | cons a l ih =>
    rw [takeGood,List.mem_cons]
    split
    · rw [List.mem_cons,ih]
      exact or_congr ⟨fun e => congrArg Subtype.val e,fun e => Subtype.eq e⟩ Iff.rfl
    rename_i ne
    exact ih.trans (or_iff_right (fun e : x.val=a => ne (e ▸ x.property))).symm

theorem good_short (P : A → Prop) [DecidablePred P] (l : List A) :
    (takeGood P l).length ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [takeGood,List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    exact Nat.le_succ_of_le ih

def subset (P : A → Prop) [DecidablePred P] (a : Enum A) : Enum (Subtype P) where
  seq := takeGood P a.seq
  every x := (good_spec P _ x).mpr (a.every _)
  clean := by
    have q (l : List A) (ok : Apart l) : Apart (takeGood P l) := by
      induction l with
      | nil => trivial
      | cons x l ih =>
        rw [takeGood]
        split
        · exact ⟨fun m => ok.1 ((good_spec _ _ _).mp m),ih ok.2⟩
        exact ih ok.2
    exact q _ a.clean

variable [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
def crossings : Enum (Crossing N) := subset (hits N) (pair (pins N) (pair (pins N) tf))

theorem crossing_bound : (crossings N).seq.length ≤ (2*(pins N).seq.length)*(pins N).seq.length := by
  have h := good_short (hits N) (pair (pins N) (pair (pins N) tf)).seq
  rw [pair_length,pair_length] at h
  exact h

end MDGrid

