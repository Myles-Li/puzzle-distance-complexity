-- SPDX-License-Identifier: MIT
-- 图 8 的一列。把四条横档各延长一个由两条可选弧组成的双支路。
-- 延长前后的强制弧即各个 Site。新支路方向与原来的竖向选择彼此独立。
import Wire
namespace ArcNet.Fork
open Marked Wire Wire.Site

inductive Row where
  | r0 | r1 | r2 | r3
  deriving DecidableEq

open Row
variable {A : Type}
def site : Row → Site A
  | r0 => top
  | r1 => high
  | r2 => low
  | r3 => bot

def tag : Site A → Site (Site A)
  | old x => old (old x)
  | top => top
  | high => high
  | low => low
  | bot => bot

def drop : Site (Site A) → Site A
  | old v => v
  | top => top
  | high => high
  | low => low
  | bot => bot

def image (x : Arc (Site A)) : Arc (Site (Site A)) := (tag x.1,x.2)
def branch (r : Row) (i : Bool) : Arc (Site (Site A)) := (old (site r),i)

theorem drop_tag (v : Site A) : drop (tag v) = v := by cases v <;> rfl

theorem image_inj : Injective (@image A) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  have e : tag x = tag y := congrArg Prod.fst h
  have ij : i = j := congrArg Prod.snd h
  exact Prod.ext (by simpa [drop_tag] using congrArg drop e) ij

theorem tag_branch (x : Arc (Site A)) (r : Row) (i : Bool) :
    image x ≠ branch r i := by
  obtain ⟨x,j⟩ := x
  cases x <;> cases r <;> simp [image,branch,tag,site]

theorem cover (x : Arc (Site (Site A))) :
    (∃ e, image e = x) ∨ ∃ r i, branch r i = x := by
  obtain ⟨x,i⟩ := x
  cases x with
  | old v =>
    cases v with
    | old y => exact Or.inl ⟨(old y,i),rfl⟩
    | top => exact Or.inr ⟨r0,i,rfl⟩
    | high => exact Or.inr ⟨r1,i,rfl⟩
    | low => exact Or.inr ⟨r2,i,rfl⟩
    | bot => exact Or.inr ⟨r3,i,rfl⟩
  | top => exact Or.inl ⟨(top,i),rfl⟩
  | high => exact Or.inl ⟨(high,i),rfl⟩
  | low => exact Or.inl ⟨(low,i),rfl⟩
  | bot => exact Or.inl ⟨(bot,i),rfl⟩

variable (g : Network (Site A))
def send (x : Arc (Site (Site A))) : Arc (Site (Site A)) :=
  match x.1 with
  | old top => (top,x.2)
  | old high => (high,x.2)
  | old low => (low,x.2)
  | old bot => (bot,x.2)
  | _ => prior (g.send (drop x.1,x.2))

def recv (x : Arc (Site (Site A))) : Arc (Site (Site A)) :=
  match x.1 with
  | old y => image (g.recv (y,x.2))
  | _ => prior (drop x.1,x.2)

theorem main_send (x : Arc (Site A)) : send g (image x) = prior (g.send x) := by
  obtain ⟨v,i⟩ := x
  cases v <;> rfl

theorem main_recv (x : Arc (Site A)) : recv g (prior x) = image (g.recv x) := rfl
theorem aux_send (r : Row) (i : Bool) :
    send g (branch r i) = (tag (site r),i) := by cases r <;> rfl

theorem left (x : Arc (Site (Site A))) : recv g (send g x) = x := by
  rcases cover x with ⟨e,rfl⟩ | ⟨r,i,rfl⟩
  · rw [main_send,main_recv,g.left]
  · cases r <;> rfl

theorem right (x : Arc (Site (Site A))) : send g (recv g x) = x := by
  obtain ⟨v,i⟩ := x
  cases v with
  | old y =>
    change send g (recv g (prior (y,i))) = _
    rw [main_recv,main_send,g.right]
    rfl
  | _ => rfl

def add : Network (Site (Site A)) where
  send := send g
  recv := recv g
  left := left g
  right := right g

def extend (k : Arc (Site A) → Bool) (bits : Row → Bool)
    (x : Arc (Site (Site A))) : Bool :=
  match x.1 with
  | old top => x.2 == bits r0
  | old high => x.2 == bits r1
  | old low => x.2 == bits r2
  | old bot => x.2 == bits r3
  | _ => k (drop x.1,x.2)

def read (q : Arc (Site (Site A)) → Bool) (e : Arc (Site A)) := q (image e)
def pick (q : Arc (Site (Site A)) → Bool) (r : Row) := q (branch r true)

theorem main_value (k : Arc (Site A) → Bool) (bits : Row → Bool)
    (e : Arc (Site A)) : extend k bits (image e) = k e := by
  obtain ⟨v,i⟩ := e
  cases v <;> rfl

theorem aux_value (k : Arc (Site A) → Bool) (bits : Row → Bool) (r : Row) (i : Bool) :
    extend k bits (branch r i) = (i == bits r) := by cases r <;> rfl

theorem local_out {k : Arc (Site A) → Bool} (ho : Out k) (bits : Row → Bool) :
    Out (extend k bits) := by
  have main (x : Site A) : extend k bits (tag x,false) ≠ extend k bits (tag x,true) := by
    change extend k bits (image (x,false)) ≠ extend k bits (image (x,true))
    rw [main_value,main_value]
    exact ho x
  have aux (r : Row) : extend k bits (branch r false) ≠ extend k bits (branch r true) := by
    rw [aux_value,aux_value]
    cases bits r <;> decide
  intro x
  cases x with
  | old y =>
    cases y with
    | old z => exact main (old z)
    | top => exact aux r0
    | high => exact aux r1
    | low => exact aux r2
    | bot => exact aux r3
  | top => exact main top
  | high => exact main high
  | low => exact main low
  | bot => exact main bot

theorem local_in {k : Arc (Site A) → Bool} (hi : In g k) (bits : Row → Bool) :
    In (add g) (extend k bits) := by
  have aux (r : Row) : extend k bits (branch r false) ≠ extend k bits (branch r true) := by
    rw [aux_value,aux_value]
    cases bits r <;> decide
  intro x
  cases x with
  | old y =>
    change extend k bits (image (g.recv (y,false))) ≠ extend k bits (image (g.recv (y,true)))
    rw [main_value,main_value]
    exact hi y
  | top => exact aux r0
  | high => exact aux r1
  | low => exact aux r2
  | bot => exact aux r3

variable {g} {k : Arc (Site A) → Bool} {q : Arc (Site (Site A)) → Bool}

theorem restored (ho : Out q) : extend (read q) (pick q) = q := by
  funext x
  rcases cover x with ⟨e,rfl⟩ | ⟨r,i,rfl⟩
  · exact main_value _ _ _
  · rw [aux_value,pick]
    have ne : q (branch r false) ≠ q (branch r true) := ho (old (site r))
    cases i <;> cases h₀ : q (branch r false) <;> cases h₁ : q (branch r true) <;>
      simp_all

theorem split_forward (h : Full g k) (bits : Row → Bool) :
    Full (add g) (extend k bits) := by
  refine ⟨local_out h.out bits,local_in g h.inp bits,?_⟩
  intro P cl x y hx
  have pass (v : Site A) : P (old v) → P (tag v) := by
    have row (r : Row) : P (old (site r)) → P (tag (site r)) := by
      intro hp
      have m := cl (branch r (bits r)) (by simp [aux_value]) hp
      change P (send g (branch r (bits r))).1 at m
      rw [aux_send] at m
      exact m
    cases v with
    | old _ => exact id
    | top => exact row r0
    | high => exact row r1
    | low => exact row r2
    | bot => exact row r3
  have go (e : Arc (Site A)) (he : k e = true) (hp : P (tag e.1)) :
      P (old (target g e)) := by
    have m := cl (image e) (by rw [main_value,he]) hp
    change P (send g (image e)).1 at m
    rw [main_send] at m
    exact m
  have all : ∀ v w, P (old v) → P (old w) :=
    h.linked (fun v => P (old v)) (fun e he hp => go e he (pass e.1 hp))
  have source (v : Site A) (hp : P (tag v)) : ∀ w, P (old w) :=
    fun w => all _ w (go (chosen k v) (chosen_true h.out v) hp)
  have each : ∀ w, P (old w) := by
    cases x with
    | old v => exact fun w => all v w hx
    | top => exact source top hx
    | high => exact source high hx
    | low => exact source low hx
    | bot => exact source bot hx
  cases y with
  | old w => exact each w
  | top => exact pass top (each top)
  | high => exact pass high (each high)
  | low => exact pass low (each low)
  | bot => exact pass bot (each bot)

theorem split_reverse (h : Full (add g) q) : Full g (read q) := by
  refine ⟨fun v => h.out (tag v),fun v => h.inp (old v),?_⟩
  intro P cl x y hx
  apply h.linked (fun v => P (drop v)) _ (old x) (old y) hx
  intro e he hp
  rcases cover e with ⟨e,rfl⟩ | ⟨r,i,rfl⟩
  · change P (drop (tag e.1)) at hp
    rw [drop_tag] at hp
    change P (drop (send g (image e)).1)
    rw [main_send]
    exact cl e he hp
  · change P (drop (send g (branch r i)).1)
    rw [aux_send]
    exact (drop_tag (site r)).symm ▸ hp

theorem loopless (h : Loopless g) : Loopless (add g) := by
  intro e
  rcases cover e with ⟨e,rfl⟩ | ⟨r,i,rfl⟩
  · change (send g (image e)).1 ≠ tag e.1
    rw [main_send]
    intro eq
    have he := congrArg drop eq
    rw [drop_tag] at he
    exact h e he
  · cases r <;> intro h <;> cases h

end ArcNet.Fork

