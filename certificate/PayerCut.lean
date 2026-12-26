-- SPDX-License-Identifier: MIT
-- 边界依赖的单牌模式表。每过一个切边，把这一步全给指定牌的表；
-- 其余步由移动的那张牌自己的表收费。每一步在所有表中恰好计一次。
import PayerFinal
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Cut

abbrev Mask := XY → Bool
abbrev Slot (n : Nat) (i : Number n) := Box (Parking.Sub [i])
abbrev Mark (n : Nat) := Tag (Number n) × Bool
def across (Z : Mask) (u v : XY) := decide (Z u≠Z v)
def move (n : Nat) (Z : Mask) (i : Number n)
    (x : Slot n i) (a : Mark n) (y : Slot n i) :=
  rule n [i] x a.1 y ∧ a.2=across Z x.2 y.2

def rate {n : Nat} (p i : Number n) (a : Mark n) : Nat :=
  if a.2 then (if i=p then 1 else 0) else (if a.1.1=some i then 1 else 0)

def Feasible (n : Nat) (Z : Mask) (p : Number n) (x : Normal n) (i : Number n) (m : Nat) :=
  ∃ l,Charged (move n Z i) (project [i] x) l (project [i] (rowGoal n)) ∧
    cost (rate p i) l=m

noncomputable def table (n : Nat) (Z : Mask) (p : Number n) (x : Normal n) (i : Number n) :=
  minimum (Feasible n Z p x i)
noncomputable def sum (n : Nat) (Z : Mask) (p : Number n) (x : Normal n) :=
  total ((labels n).map (table n Z p x))

variable {n m k : Nat} {Z : Mask} {x y : Normal n} {p i : Number n}

theorem charged_one (n : Nat) (p : Number n) (a : Full (Number n)) (b : Bool) (i : Number n) :
    rate p i (forget [i] a,b) = if i=(if b then p else a.1) then 1 else 0 := by
  cases b
  · by_cases h : i=a.1
    · simp [rate,forget,h]
    have g : a.1≠i := Ne.symm h
    simp [rate,forget,g,h]
  simp [rate]

theorem next {m : Nat} (a : Full (Number n))
    (e : ∀ l,rule n l (project l x) (forget l a) (project l y)) (paid : Feasible n Z p y i m) :
    Feasible n Z p x i ((if i=(if across Z x.2 y.2 then p else a.1) then 1 else 0)+m) := by
  obtain ⟨l,q,hm⟩ := paid
  have step : move n Z i (project [i] x) (forget [i] a,across Z x.2 y.2) (project [i] y) :=
    ⟨e [i],rfl⟩
  refine ⟨_,Charged.cons step q,?_⟩
  rw [cost_cons,charged_one,hm]

theorem count_once {T : Type} [DecidableEq T] {l : List T} {i : T}
    (clean : Distinct l) (has : i∈l) (q : Nat) :
    total (l.map (fun j => if j=i then q else 0))=q := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨fresh,unique⟩ := clean
    rw [List.map_cons,total]
    by_cases eq : j=i
    · subst j
      rw [if_pos rfl]
      have noz : total (l.map (fun j => if j=i then q else 0))=0 := by
        apply Eq.trans _ (total_zero l)
        apply total_eq_on
        intro u hu
        rw [if_neg (fun e : u=i => fresh (e ▸ hu))]
      rw [noz,Nat.add_zero]
    rw [if_neg eq,Nat.zero_add]
    exact ih unique (by simpa [Ne.symm eq] using has)

theorem account (run : Walk (RealEdge n) x m (rowGoal n)) (Z : Mask) (p : Number n) :
    ∃ f : Number n → Nat, (∀ i,Feasible n Z p x i (f i)) ∧ total ((labels n).map f)=m := by
  have more : ∀ {u v d},Walk (RealEdge n) u d v → ∀ (f : Number n → Nat),
      (∀ i,Feasible n Z p v i (f i)) →
      ∃ g : Number n → Nat,(∀ i,Feasible n Z p u i (g i)) ∧
        total ((labels n).map g)=d+total ((labels n).map f) := by
    intro u v d path
    induction path with
    | root => exact fun f ok => ⟨f,ok,(Nat.zero_add _).symm⟩
    | @snoc d v z _ last ih =>
      intro f ok
      obtain ⟨a,e⟩ := simulate n _ _ last
      let trigger := if across Z v.2 z.2 then p else a.1
      let step := fun i => if i=trigger then 1 else 0
      obtain ⟨g,valid,amount⟩ := ih (fun i => step i+f i) (fun i => next a e (ok i))
      refine ⟨g,valid,?_⟩
      rw [amount,total_add,show total ((labels n).map step)=1 from
        count_once (clean_labels n) (complete_labels n trigger) 1,Nat.add_assoc]
  obtain ⟨g,ok,count⟩ := more run (fun _ => 0) (fun _ => ⟨[],.root,rfl⟩)
  rw [total_zero,Nat.add_zero] at count
  exact ⟨g,ok,count⟩

theorem sound (run : Walk (RealEdge n) x m (rowGoal n)) (Z : Mask) (p : Number n) :
    sum n Z p x≤m := by
  obtain ⟨g,ok,eq⟩ := account run Z p
  exact Nat.le_trans (total_mono _ g _ (fun i _ => minimum_le (ok i))) (Nat.le_of_eq eq)

theorem consistency (e : RealEdge n x y) (run : Walk (RealEdge n) y m (rowGoal n))
    (Z : Mask) (p : Number n) : sum n Z p x≤sum n Z p y+1 := by
  obtain ⟨g,ok,_⟩ := account run Z p
  obtain ⟨a,h⟩ := simulate n _ _ e
  let trigger := if across Z x.2 y.2 then p else a.1
  let step := fun i => if i=trigger then 1 else 0
  apply Nat.le_trans (total_mono _ (fun i => step i+table n Z p y i) _ _)
  · rw [total_add,show total ((labels n).map step)=1 from
        count_once (clean_labels n) (complete_labels n trigger) 1,Nat.add_comm]
    exact Nat.le_refl _
  intro i _
  exact minimum_le (next a h (minimum_spec (P:=Feasible n Z p y i) ⟨_,ok i⟩).1)

#print axioms charged_one
#print axioms account
#print axioms sound
#print axioms consistency
end Geo.Cut
