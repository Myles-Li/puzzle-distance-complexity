-- SPDX-License-Identifier: MIT
-- 以每个通用位对应的 K 连接点为控制点。开启时只留一个出口，关闭时不留出口。
import LoopQProtect
import Uncertain
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node)
open SAT.Node Network.Pin

def ids : (q : Nat) → List (Fin q)
  | 0 => []
  | q+1 => ⟨0,Nat.zero_lt_succ q⟩ :: (ids q).map Fin.succ

theorem ids_len (q : Nat) : (ids q).length=q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [ids,ih]

theorem ids_all {q : Nat} (i : Fin q) : i∈ids q := by
  induction q with
  | zero => exact Fin.elim0 i
  | succ q ih =>
    rw [ids,List.mem_cons]
    by_cases e : i.val=0
    · exact .inl (Fin.ext e)
    let j : Fin q := ⟨i.val-1,by omega⟩
    exact .inr (List.mem_map.mpr ⟨j,ih j,Fin.ext (by simp [j]; omega)⟩)

theorem uniq_map {A B : Type} (f : A → B) (inj : ∀ x y, f x=f y → x=y)
    {xs : List A} (h : uniq xs) : uniq (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,ih h.2⟩
    intro m
    obtain ⟨y,a,b⟩ := List.mem_map.mp m
    exact h.1 (inj _ _ b ▸ a)

theorem ids_clean (q : Nat) : uniq (ids q) := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,uniq_map Fin.succ (fun x y e => Fin.ext (Nat.succ.inj (congrArg Fin.val e))) ih⟩
    intro m
    obtain ⟨y,_,b⟩ := List.mem_map.mp m
    have t : y.val+1=0 := congrArg Fin.val b
    omega

variable {q : Nat} (cs : Raw)

def locate (j : Nat) : List (Fin q) → Option (Fin q)
  | [] => none
  | i::is => if key cs i=j then some i else locate j is

def ownerAt (cs : Raw) (q j : Nat) := locate (q:=q) cs j (ids q)

theorem locate_eq {j : Nat} {is : List (Fin q)} {i : Fin q} :
    locate cs j is=some i ↔ i∈is ∧ key cs i=j := by
  induction is with
  | nil => simp [locate]
  | cons a is ih =>
    rw [locate,List.mem_cons]
    by_cases e : key cs a=j
    · rw [if_pos e]
      constructor
      · intro h; cases h; exact ⟨.inl rfl,e⟩
      rintro ⟨_,f⟩
      rw [key_inj cs (e.trans f.symm)]
    rw [if_neg e,ih]
    exact ⟨fun h => ⟨.inr h.1,h.2⟩,fun h =>
      ⟨h.1.resolve_left (fun h' => e (h' ▸ h.2)),h.2⟩⟩

theorem ownerAt_eq {j : Nat} (i : Fin q) :
    ownerAt cs q j=some i ↔ key cs i=j := by
  simp [ownerAt,locate_eq,ids_all]

theorem owner_key (i : Fin q) : ownerAt cs q (key cs i)=some i :=
  (ownerAt_eq cs i).mpr rfl

def branch (j : Nat) (d : Bool) := if d then L j else U j

def permit (on : Bool) (x : Fin q → Bool) : Node → Node → Bool
  | K j, v =>
    match ownerAt cs q j with
    | none => true
    | some i => on && decide (v=branch j (x i))
  | _,_ => true

def cut (on : Bool) (x : Fin q → Bool) (u v : Node) :=
  arc (form cs q) u v && permit cs on x u v

def whole (q : Nat) := sequence (padded cs q)
def team (q : Nat) := expand (whole cs q)
def number (q : Nat) := code (team cs q)
def pin (i : Fin q) := number cs q (O (K (key cs i)))
def dest (i : Fin q) (b : Bool) := number cs q (I (branch (key cs i) b))
def stem (i : Fin q) := number cs q (M (K (key cs i)))
def coreEdges (q : Nat) := compiled (whole cs q) (cut cs false (fun _ : Fin q => false))
def pool (q : Nat) := nodes (team cs q)
def marked (q : Nat) := (ids q).map (pin cs)
def plain (q : Nat) := (pool cs q).filter (fun x => decide (x∉marked cs q))

def net (q : Nat) : Net (Fin q) where
  base := plain cs q
  ids := ids q
  pin := pin cs
  dest := dest cs
  core := coreEdges cs q

theorem whole_ok (q : Nat) : Enumeration (live (form cs q)) (whole cs q) :=
  enumeration _

theorem team_ok (q : Nat) : Enumeration (PinSet (live (form cs q))) (team cs q) :=
  (whole_ok cs q).expandEnum

theorem cut_sub {on : Bool} {x : Fin q → Bool} {u v : Node} (h : cut cs on x u v=true) :
    arc (form cs q) u v=true := (Bool.and_eq_true _ _).mp h |>.1

theorem cut_net (x : Fin q → Bool) :
    DNet (live (form cs q)) (cut cs true x) (K 0) (lastK (form cs q)) := by
  have a := network (form cs q)
  exact ⟨a.source,a.sink,fun v h e => a.first v h (cut_sub cs e),
    fun v h e => a.last v h (cut_sub cs e)⟩

end LoopLock.Quant
#print axioms LoopLock.Quant.ids
#print axioms LoopLock.Quant.net
#print axioms LoopLock.Quant.cut_net

