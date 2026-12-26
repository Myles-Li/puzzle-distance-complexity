-- SPDX-License-Identifier: MIT
-- 有限编号。提供 W 的一份无重复枚举，生成全体交口、管、保留交口的列表。
import DirectedTRVB
namespace DirectedTRVB
open CutTree Marked Hub Tube
variable {W A B : Type}

def Apart : List A → Prop
  | [] => True
  | a::l => a ∉ l ∧ Apart l

structure Enum (W : Type) where
  seq : List W
  every : ∀ w, w ∈ seq
  clean : Apart seq

theorem mem_plus {x : A} {l r : List A} : x ∈ l ++ r ↔ x ∈ l ∨ x ∈ r := by
  induction l with
  | nil => simp
  | cons y l ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem apart_join {l r : List A} (a : Apart l) (b : Apart r)
    (dis : ∀ x, x ∈ l → x ∉ r) : Apart (l ++ r) := by
  induction l with
  | nil => exact b
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := a
    refine ⟨?_,ih hl (fun z hz => dis z (List.mem_cons_of_mem _ hz))⟩
    intro h
    rcases mem_plus.mp h with h | h
    · exact hx h
    · exact dis x (by simp) h

theorem apart_map {l : List A} {f : A → Nat} (a : Apart l)
    (inj : ∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) :
    Junction.distinct (l.map f) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := a
    refine ⟨?_,ih hl (fun z hz w hw =>
      inj z (List.mem_cons_of_mem _ hz) w (List.mem_cons_of_mem _ hw))⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact hx ((inj y (List.mem_cons_of_mem _ hy) x (by simp) eq) ▸ hy)

def gather (f : W → List A) : List W → List A
  | [] => []
  | w :: ws => f w ++ gather f ws

theorem mem_gather {f : W → List A} {ws : List W} {x : A} :
    x ∈ gather f ws ↔ ∃ w, w ∈ ws ∧ x ∈ f w := by
  induction ws with
  | nil => simp [gather]
  | cons w ws ih =>
    rw [gather,mem_plus,ih]
    constructor
    · rintro (h | ⟨v,hv,h⟩)
      · exact ⟨w,by simp,h⟩
      · exact ⟨v,List.mem_cons_of_mem _ hv,h⟩
    · rintro ⟨v,hv,h⟩
      rcases List.mem_cons.mp hv with rfl | h'
      · exact Or.inl h
      · exact Or.inr ⟨v,h',h⟩

theorem len_gather {f : W → List A} {n : Nat} (ws : List W)
    (len : ∀ w, (f w).length = n) : (gather f ws).length = n * ws.length := by
  induction ws with
  | nil => simp [gather]
  | cons w ws ih =>
    rw [gather,List.length_append,len,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem apart_gather {ws : List W} {f : W → List A} (clean : Apart ws)
    (owner : A → Option W) (small : ∀ w, Apart (f w))
    (group : ∀ w a, a ∈ f w → owner a = some w) : Apart (gather f ws) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨hw,hl⟩ := clean
    refine apart_join (small w) (ih hl) ?_
    intro a ha h
    obtain ⟨v,hv,ma⟩ := mem_gather.mp h
    have eq := Option.some.inj ((group v a ma).symm.trans (group w a ha))
    exact hw (eq ▸ hv)

def pos [DecidableEq A] (x : A) : List A → Nat
  | [] => 0
  | y::t => if x = y then 0 else pos x t + 1

def atPos : List A → Nat → Option A
  | [],_ => none
  | y::_,0 => some y
  | _::t,i+1 => atPos t i

theorem lookup [DecidableEq A] {x : A} {l : List A} (h : x ∈ l) :
    atPos l (pos x l) = some x := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rw [pos]
    split
    · subst x
      rfl
    · rename_i ne
      exact ih ((List.mem_cons.mp h).resolve_left ne)

theorem pos_inj [DecidableEq A] {x y : A} {l : List A}
    (hx : x ∈ l) (hy : y ∈ l) (h : pos x l = pos y l) : x = y := by
  have p := lookup hx
  rw [h,lookup hy] at p
  exact (Option.some.inj p).symm

theorem at_mem {x : A} {l : List A} {i : Nat} (h : atPos l i = some x) : x ∈ l := by
  induction l generalizing i with
  | nil => cases i <;> contradiction
  | cons y l ih =>
    cases i with
    | zero => exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
    | succ i => exact List.mem_cons_of_mem _ (ih h)

theorem at_inverse [DecidableEq A] {x : A} {l : List A} {i : Nat}
    (clean : Apart l) (h : atPos l i = some x) : pos x l = i := by
  induction l generalizing i with
  | nil => cases i <;> contradiction
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := clean
    cases i with
    | zero =>
      have : y = x := Option.some.inj h
      simp [pos,this]
    | succ i =>
      have mem : x ∈ l := at_mem (i := i) h
      have ne : x ≠ y := fun e => hy (e ▸ mem)
      rw [pos,if_neg ne,ih hl h]

def home : Hub W → V W
  | arc e => e.1
  | p w _ | q w _ => some w

def mark : Tube W → V W
  | direct v _ => v
  | twin _ => none
  | spoke w _ _ | center w | tooth w _ | rail w _ => some w

def localHubs (w : W) : List (Hub W) :=
  [arc (some w,false),arc (some w,true),q w false,q w true,p w false,p w true]

def localPipes (w : W) : List (Tube W) :=
  [direct (some w) false,direct (some w) true,spoke w false false,
   spoke w false true,spoke w true false,spoke w true true,
   center w,tooth w false,tooth w true,rail w 0,rail w 1,rail w 2]

def localKept (k : Edge W → Bool) (w : W) : List (Hub W) :=
  [arc (chosen k (some w)),q w false,q w true,p w true]

theorem hub_block (w : W) : Apart (localHubs w) := by simp [localHubs,Apart]
theorem pipe_block (w : W) : Apart (localPipes w) := by
  simp [localPipes,Apart]

theorem hub_home (a : Hub W) (w : W) : a ∈ localHubs w ↔ home a = some w := by
  cases a with
  | arc e => rcases e with ⟨v,i⟩; cases i <;> simp [localHubs,home]
  | q v i | p v i => cases i <;> simp [localHubs,home]

theorem fin3 (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  revert i
  decide

theorem pipe_home (a : Tube W) (w : W) : a ∈ localPipes w ↔ mark a = some w := by
  cases a with
  | direct v s | tooth v s => cases s <;> simp [localPipes,mark]
  | twin s | center s => simp [localPipes,mark]
  | spoke v s i => cases s <;> cases i <;> simp [localPipes,mark]
  | rail v i => rcases fin3 i with rfl | rfl | rfl <;> simp [localPipes,mark]

variable (e : Enum W)

def hubs : List (Hub W) :=
  arc (none,false) :: arc (none,true) :: gather localHubs e.seq

def ordinary : List (Tube W) :=
  direct none false :: twin false :: gather localPipes e.seq

def root : Tube W := direct none true
def cut : Tube W := twin true

def selection (k : Edge W → Bool) : List (Hub W) :=
  arc (chosen k none) :: gather (localKept k) e.seq

def count : Nat := 4 * e.seq.length + 1

theorem all_hubs (a : Hub W) : a ∈ hubs e := by
  cases h : home a with
  | none =>
    cases a with
    | p | q => contradiction
    | arc x =>
      obtain ⟨v,b⟩ := x
      change v = none at h
      subst v
      cases b <;> simp [hubs]
  | some w =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_gather.mpr ⟨w,e.every w,(hub_home _ _).mpr h⟩))

theorem ordinary_iff (a : Tube W) : a ∈ ordinary e ↔ a ≠ root ∧ a ≠ cut := by
  cases h : mark a with
  | none =>
    cases a with
    | direct v b =>
      change v = none at h
      subst v
      cases b <;> simp [ordinary,root,cut,mem_gather,pipe_home,mark]
    | twin b => cases b <;> simp [ordinary,root,cut,mem_gather,pipe_home,mark]
    | _ => contradiction
  | some w =>
    have inlist : a ∈ ordinary e := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (mem_gather.mpr ⟨w,e.every w,(pipe_home _ _).mpr h⟩))
    exact ⟨fun _ => ⟨by intro ne; subst a; contradiction,
      by intro ne; subst a; contradiction⟩, fun _ => inlist⟩

theorem hubs_clean : Apart (hubs e) := by
  have hg : Apart (gather localHubs e.seq) :=
    apart_gather e.clean home hub_block (fun w a => (hub_home a w).mp)
  simp [hubs,Apart,hg,mem_gather,hub_home,home]

theorem ordinary_clean : Apart (ordinary e) := by
  have hg : Apart (gather localPipes e.seq) :=
    apart_gather e.clean mark pipe_block (fun w a => (pipe_home a w).mp)
  simp [ordinary,Apart,hg,mem_gather,pipe_home,mark]

theorem ordinary_len : (ordinary e).length + 1 = 3 * count e := by
  rw [ordinary,List.length_cons,List.length_cons,
    len_gather (f := localPipes) (n := 12) _ (fun _ => rfl),count]
  omega

theorem hubs_len : (hubs e).length = 6 * e.seq.length + 2 := by
  rw [hubs,List.length_cons,List.length_cons,
    len_gather (f := localHubs) (n := 6) _ (fun _ => rfl)]

theorem selection_len (k : Edge W → Bool) : (selection e k).length = count e := by
  rw [selection,List.length_cons,len_gather (f := localKept k) (n := 4) _ (fun _ => rfl)]
  rfl

theorem selected {k : Edge W → Bool} (ho : Out k) (a : Hub W) :
    a ∈ selection e k ↔ kept k a := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact chosen_true ho _
    obtain ⟨w,_,hw⟩ := mem_gather.mp h
    simp only [localKept,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact chosen_true ho _
    · trivial
    · trivial
    · rfl
  · intro h
    cases a with
    | arc x =>
      have hx : chosen k x.1 = x := chosen_of_true ho h
      rw [←hx]
      cases x.1 with
      | none => exact List.mem_cons.mpr (Or.inl rfl)
      | some w => exact List.mem_cons_of_mem _ (mem_gather.mpr
          ⟨w,e.every w,List.mem_cons.mpr (Or.inl rfl)⟩)
    | q w b =>
      exact List.mem_cons_of_mem _ (mem_gather.mpr
        ⟨w,e.every w,by cases b <;> simp [localKept]⟩)
    | p w b =>
      change b = true at h
      subst b
      exact List.mem_cons_of_mem _ (mem_gather.mpr ⟨w,e.every w,by simp [localKept]⟩)

end DirectedTRVB

