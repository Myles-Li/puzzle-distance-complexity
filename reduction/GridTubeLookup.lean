-- SPDX-License-Identifier: MIT
import GridMaterial
import LookupCost
import GridReach
/-!
把制管后的每块微方片和所属管号一同列出。反解时用此有限表顺序查号。
查询代价仅按有界记录、链表迭代和字运算计，不把管号函数的调用当作常数。
-/
namespace Grid.Decoding
open TileCharge Physical Upper.Effort
variable {n j : Nat} {m : Mark} {x : Cell} {k : Kit} {β : Pos n}

abbrev Book := List (Nat × Mark)

def publish (bank : Nat → Parts) : List Nat → Book
  | [] => []
  | i::is => (boxes (bank i)).map (fun t => (i,t)) ++ publish bank is

def ledger (k : Kit) := publish k.bank k.ids

theorem recorded (bank : Nat → Parts) (js : List Nat) :
    (j,m)∈publish bank js ↔ j∈js ∧ Upper.Unit.box m ∈ bank j := by
  induction js with
  | nil => simp [publish]
  | cons i js ih =>
    rw [publish,concat_member,List.mem_map,ih]
    constructor
    · rintro (⟨t,ht,e⟩|⟨hj,h⟩)
      · cases e
        exact ⟨by simp,(boxes_spec _ _).mp ht⟩
      exact ⟨List.mem_cons.mpr (.inr hj),h⟩
    rintro ⟨hj,h⟩
    rcases List.mem_cons.mp hj with rfl|old
    · exact .inl ⟨_,(boxes_spec _ _).mpr h,rfl⟩
    exact .inr ⟨old,h⟩

theorem pub_size (bank : Nat → Parts) (js : List Nat) :
    (publish bank js).length=(collectMarks bank js).length := by
  induction js with
  | nil => rfl
  | cons => simp_all [publish,collectMarks]

theorem ledger_size (h : k.Ready n) (home : emb β=corner0) :
    4*(ledger k).length≤n*n := by
  rw [ledger,pub_size]
  exact h.count_all home

def label (x : Cell) : Book → Meter (Option Nat)
  | [] => ⟨none,1⟩
  | (i,t)::s =>
    if x∈t.labels then ⟨some i,7⟩
    else let tail := label x s
         ⟨tail.out,tail.cost+7⟩

theorem label_price (x : Cell) (tab : Book) : (label x tab).cost ≤ 7*tab.length+1 := by
  induction tab with
  | nil => exact Nat.le_refl _
  | cons p s ih =>
    cases p
    simp only [label,List.length_cons,Nat.mul_succ]
    split <;> simp only <;> omega

theorem label_hit {book : Book} (hit : (label x book).out=some j) :
    ∃ m, (j,m)∈book ∧ x∈m.labels := by
  induction book with
  | nil => contradiction
  | cons p s ih =>
    obtain ⟨i,t⟩ := p
    simp only [label] at hit
    split at hit
    · cases hit
      exact ⟨t,by simp,by assumption⟩
    obtain ⟨m,hm,hx⟩ := ih hit
    exact ⟨m,List.mem_cons.mpr (.inr hm),hx⟩

theorem label_miss {book : Book} (off : (label x book).out=none)
    (mem : (j,m)∈book) : x∉m.labels := by
  induction book with
  | nil => contradiction
  | cons p s ih =>
    obtain ⟨i,t⟩ := p
    simp only [label] at off
    split at off
    · contradiction
    rcases List.mem_cons.mp mem with eq|old
    · cases eq
      assumption
    exact ih off old

def read (table : Book) : Pipe := fun x => (label x table).out

theorem read_ledger (h : k.Ready n) : read (ledger k)=k.plan.tube := by
  funext x
  change (label x (ledger k)).out=assign k.raw.owner k.raw.marks x
  cases e : (label x (ledger k)).out with
  | none =>
    cases t : assign k.raw.owner k.raw.marks x with
    | none => rfl
    | some j =>
      obtain ⟨m,hm,hx,_⟩ := assign_member t
      obtain ⟨i,hi,u⟩ := (h.lists m).mp hm
      exact False.elim (label_miss e ((recorded _ _ (j:=i)).mpr ⟨hi,u⟩) hx)
  | some j =>
    obtain ⟨m,hm,hx⟩ := label_hit e
    obtain ⟨hj,hit⟩ := (recorded _ _).mp hm
    rw [assign_here h.fresh ((h.lists m).mpr ⟨j,hj,hit⟩) hx,h.owns hj hit]

#print axioms ledger_size
#print axioms label_price
#print axioms read_ledger

def isPipe (tab : Book) (u : Nat) (y : Cell) : Meter Bool :=
  let t := label y tab
  ⟨decide (t.out=some u),t.cost+2⟩

def contact (tab : Book) (u : Nat) (x : Cell) : Meter Bool :=
  let m := someTrue (isPipe tab u) (Scan.neighbors x)
  ⟨m.out,m.cost+10⟩

theorem contact_ok (tab : Book) (u : Nat) (x : Cell) :
    (contact tab u x).out=Scan.hit (read tab) u x ∧
    (contact tab u x).cost ≤ 28*tab.length+22 := by
  constructor
  · exact someTrue_eq _ _ (fun _ => rfl) _
  have le (y : Cell) : (isPipe tab u y).cost≤7*tab.length+3 :=
    Nat.add_le_add_right (label_price y tab) 2
  have cost := someTrue_bound (f:=isPipe tab u) le (Scan.neighbors x)
  rw [show (Scan.neighbors x).length=4 by rfl] at cost
  simp only [contact]
  omega

def openAt (tab : Book) (x : Cell) : Meter Bool :=
  let t := label x tab
  ⟨decide (t.out=none),t.cost+4⟩

def exposed (tab : Book) (vis : List Cell) := keep (openAt tab) vis

theorem exposed_ok (tab : Book) (vis : List Cell) :
    (exposed tab vis).out=Scan.cleared (read tab) vis ∧
    (exposed tab vis).out.length≤vis.length ∧
    (exposed tab vis).cost≤vis.length*(7*tab.length+5) := by
  refine ⟨keep_eq _ _ (fun _ => rfl) _,?_,keep_bound
    (f:=openAt tab) (fun x => Nat.add_le_add_right (label_price x tab) 4) vis⟩
  unfold exposed
  induction vis with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [keep,List.length_cons]
    split <;> simp [List.length_cons] <;> omega

#print axioms contact_ok
#print axioms exposed_ok


end Grid.Decoding
