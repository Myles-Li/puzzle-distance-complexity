-- SPDX-License-Identifier: MIT
import MDBBoard
/-!
给定模式和未细分的端口轨迹，从真实布线表生成细分轨迹和物理端口日志。
模式作为按门编号可读的位表，保底模式只需按标签分类。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid MDGrid.Tables MDFlow
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

abbrev Marks := List (Mark T C (Crossing N))
abbrev Journal := Log (Units T C (Crossing N))

def push {A : Type} (x : A) (p : Bill (List A)) : Bill (List A) :=
  ⟨x::p.val,p.time+2⟩

def expand (b : Data N) (ρ : T → Bool) (p : Pin T C) :
    List (Port T C) → Bill (Marks N)
  | [] => tag (via N b p) Sum.inr
  | i::xs =>
    cat (tag (via N b p) Sum.inr)
      (push (.inl i) (expand b ρ (some (out ρ i)) xs))

theorem expand_ok (ρ : T → Bool) (p : Pin T C) (xs : List (Port T C)) :
    (expand N (spec N) ρ p xs).val=inflate (split N) ρ p xs ∧
    (expand N (spec N) ρ p xs).time≤
      (size N+8)*(xs.length+1)+4*(inflate (split N) ρ p xs).length := by
  induction xs generalizing p with
  | nil =>
    have h := via_ok N p
    simp only [expand,tag_val,tag_time,h.1,inflate,List.length_map,List.length_nil,
      Nat.zero_add,Nat.mul_one,true_and]
    omega
  | cons i xs ih =>
    have h := via_ok N p
    have k := ih (some (out ρ i))
    simp only [expand,cat,tag_val,tag_time,h.1,push,k.1,inflate,List.length_append,
      List.length_map,List.length_cons,true_and]
    rw [Nat.mul_succ]
    omega

def journal (b : Data N) (ρ : T → Bool) (p : WidePin N) :
    Marks N → Bill (Journal N)
  | [] =>
    let i := post N b p
    let j := post N b i.val.2.2.2
    ⟨[(.inr p,i.val.2.1,j.val.1)],i.time+j.time+1⟩
  | x::xs =>
    let i := post N b p
    let j := post N b i.val.2.2.2
    let y := wideOut ρ x
    let u := post N b (some x)
    let v := post N b (some y)
    let t := journal b ρ (some y) xs
    ⟨(.inr p,i.val.2.1,j.val.1)::(.inl (node x),u.val.1,v.val.2.1)::t.val,
      i.time+j.time+u.time+v.time+t.time+4⟩

theorem journal_ok (ρ : T → Bool) (p : WidePin N) (xs : Marks N) :
    (journal N (spec N) ρ p xs).val=chainLog (layout N) p (MDCalls.build ρ xs) ∧
    (journal N (spec N) ρ p xs).time≤(4*size N+8)*(xs.length+1) := by
  induction xs generalizing p with
  | nil =>
    have a := (post_ok N p).2
    have b := (post_ok N ((split N).next p)).2
    simp only [journal,(post_ok N _).1,List.length_nil,Nat.zero_add,Nat.mul_one]
    exact ⟨rfl,by omega⟩
  | cons x xs ih =>
    have a := (post_ok N p).2
    have b := (post_ok N ((split N).next p)).2
    have u := (post_ok N (some x)).2
    have v := (post_ok N (some (wideOut ρ x))).2
    have k := ih (some (wideOut ρ x))
    simp only [journal,(post_ok N _).1,List.length_cons,k.1]
    rw [Nat.mul_succ]
    exact ⟨rfl,by omega⟩

def series (b : Data N) (ρ : T → Bool) (xs : List (Port T C)) :=
  (expand N b ρ none xs).bind (journal N b ρ none)

def calls (ρ : T → Bool) (xs : List (Port T C)) :=
  RouteBook.series (layout N) ρ (widen (split N) ρ xs)

variable {ρ : T → Bool} {xs : List (Port T C)}

theorem calls_short (v : MDFlow.Valid N ρ xs) :
    (calls N ρ xs).length=Script.requests N ∧ Script.requests N+1≤size N := by
  refine ⟨?_,requests N⟩
  rw [calls,RouteBook.series_size,wide_length (N:=N) (v.widen (split N)) (crossings N)]
  rfl

theorem series_ok (v : MDFlow.Valid N ρ xs) :
    (series N (spec N) ρ xs).val=calls N ρ xs ∧
    (series N (spec N) ρ xs).time≤20*((size N+1)*(size N+1)) := by
  let ys := widen (split N) ρ xs
  have len : ys.length=3*N.taps.seq.length+2*N.clocks.seq.length+
    2*(crossings N).seq.length := wide_length (N:=N) (v.widen (split N)) (crossings N)
  have q := requests N
  rw [Script.requests] at q
  have l := valid_length v
  have i : xs.length+1≤size N := by omega
  have j : ys.length+1≤size N := by omega
  have e := expand_ok N ρ none xs
  have z := journal_ok N ρ none ys
  rw [series,Bill.bind]
  dsimp only
  rw [e.1]
  refine ⟨z.1,?_⟩
  change _+(journal N (spec N) ρ none ys).time+1≤_
  have E : (expand N (spec N) ρ none xs).time≤
      (size N+8)*size N+4*ys.length :=
    Nat.le_trans e.2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ i) _)
  have Z := Nat.le_trans z.2 (Nat.mul_le_mul_left (4*size N+8) j)
  have pos := Nat.zero_le (size N*size N)
  simp only [Nat.add_mul,Nat.mul_succ,Nat.one_mul,Nat.mul_assoc] at E Z ⊢
  omega

#print axioms series_ok

end MDBudget.Output
