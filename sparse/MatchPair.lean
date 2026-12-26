-- 同一批标签两端分别配平。第二端须跟随第一端决定的组，强制改组只增加两批改组量。
import sparse.MatchDeficit
namespace MultiMatch
open SharedLine Freight
variable {M k i j z m x : Nat} {a b : Perm M} {T U : Tree M k}

structure Linked (T U : Tree M k) : Prop where
  same : T.label 0=U.label 0
  group : T.seat 0=U.seat 0
  pin : T.pin=U.pin
  parent : ∀ i j, i≤j → j≤k → ∀ x y, x<M → y<M →
    U.seat j x=U.seat j y → U.seat i x=U.seat i y

def change (T U : Tree M k) (a : Perm M) (i x : Nat) :=
  if T.label 0 x=T.seat 0 (a x) then U.label i x else U.seat i (a x)

def adjust (e : Linked T U) (a : Perm M) : Tree M k where
  label := change T U a
  seat := U.seat
  pin := U.pin
  nested := by
    intro i j h jk x y hx hy eq
    unfold change at eq ⊢
    split at eq
    · rename_i p
      rw [if_pos p]
      exact U.nested _ _ h jk _ _ hx hy eq
    · rename_i p
      rw [if_neg p]
      exact e.parent _ _ h jk _ _ (a.valid _ hx) hy eq

theorem same_group (e : Linked T U) (a : Perm M) (x : Nat) :
    (adjust e a).label 0 x = U.seat 0 (a x) := by
  simp only [adjust,change,e.same,e.group]
  split <;> first | assumption | rfl

theorem exact_root (e : Linked T U) (a : Perm M) (z : Nat) :
    total M (request (adjust e a) 0 z) = total M (places (adjust e a) 0 z) := by
  refine Eq.trans (total_change _ ?_) (a.total_eq (places U 0 z))
  intro i _
  rw [request,same_group]
  rfl

structure Pins (T : Tree M k) (a : Perm M) : Prop where
  hold : ∀ x, x<M → T.pin x=true → T.label k x=T.seat k (a x)

theorem Pins.group (p : Pins T a) (hx : x<M) (px : T.pin x=true) :
    T.label 0 x=T.seat 0 (a x) :=
  T.nested 0 k (Nat.zero_le _) (Nat.le_refl _) _ _ hx (a.valid _ hx) (p.hold _ hx px)

theorem adjust_capacity (e : Linked T U) (p : Pins T a) (caps : Capacity U) :
    Capacity (adjust e a) := by
  intro z
  refine Nat.le_trans (Nat.le_of_eq (total_change _ ?_)) (caps z)
  intro x hx
  by_cases pin : T.pin x=true
  · simp only [locked,adjust,change,if_pos (p.group hx pin)]
  simp only [locked,adjust,←e.pin,pin,false_and,if_false]

theorem adjust_pins (e : Linked T U) (p : Pins T a) (q : Pins (adjust e a) b) :
    Pins U b := by
  constructor
  intro x hx u
  have z := q.hold x hx u
  rw [←e.pin] at u
  simpa only [adjust,change,if_pos (p.group hx u)] using z

def fees (T : Tree M k) (i m : Nat) := total m (overflow T i)

theorem one_err (e : Linked T U) (a : Perm M) (i z : Nat) :
    overflow (adjust e a) i z ≤ overflow U i z +
      total M (fun x => request (adjust e a) i z x * miss T a 0 x) := by
  have d := total_mono M (f:=request (adjust e a) i z)
    (g:=fun x => request U i z x + request (adjust e a) i z x * miss T a 0 x) (by
      intro x _
      simp only [adjust,request,change,miss]
      split <;> split <;> simp)
  rw [total_add] at d
  change total M (request (adjust e a) i z) ≤ total M (request U i z) + _ at d
  unfold overflow
  change total M (request (adjust e a) i z) - total M (places U i z) ≤ _
  omega

theorem additional (e : Linked T U) (a : Perm M) (i m : Nat) :
    fees (adjust e a) i m ≤ fees U i m + total M (miss T a 0) := by
  let r := fun z x => request (adjust e a) i z x * miss T a 0 x
  have d := total_mono m (fun z _ => one_err e a i z)
  rw [total_add,transpose m M r] at d
  refine Nat.le_trans d (Nat.add_le_add_left ?_ _)
  apply total_mono
  intro x _
  have eq : (fun z => r z x) = (fun z => miss T a 0 x *
      (if z=(adjust e a).label i x then 1 else 0)) := by
    funext z
    simp only [r,request,eq_comm,Nat.mul_comm (miss _ _ _ _)]
  rw [eq,total_mul,one_cell]
  split <;> simp

theorem bad_after (e : Linked T U) (a b : Perm M) (i : Nat) :
    total M (miss U b i) ≤ total M (miss (adjust e a) b i) + total M (miss T a 0) := by
  rw [←total_add]
  apply total_mono
  intro x _
  by_cases pin : T.label 0 x=T.seat 0 (a x)
  · simp only [miss,adjust,change,if_pos pin,Nat.add_zero];omega
  rw [show miss T a 0 x=1 by exact if_neg pin]
  exact Nat.le_trans (miss_one _ _ _ _) (Nat.le_add_left _ _)

theorem right_bound (e : Linked T U) (opt : Best (adjust e a) b) (ik : i≤k)
    (old : Labels U i m) (new : ∀ y, y<M → U.seat i y < m) :
    total M (miss U b i) ≤ fees U i m + 2*total M (miss T a 0) := by
  have all : Labels (adjust e a) i m := by
    intro x hx
    simp only [adjust,change]
    split
    · exact old _ hx
    · exact new _ (a.valid _ hx)
  have x := bad_after e a b i
  rw [opt.paid ik all] at x
  have y := additional e a i m
  unfold fees at y ⊢
  omega

structure Paired (T U : Tree M k) (a b : Perm M) : Prop where
  first : Pins T a
  second : Pins U b
  matchGroup : ∀ x, x<M → T.seat 0 (a x)=U.seat 0 (b x)
  fee1 : ∀ i, i≤k → ∀ m, Labels T i m → total M (miss T a i)=fees T i m
  fee2 : ∀ i, i≤k → ∀ m, Labels U i m → (∀ y, y<M → U.seat i y < m) →
    total M (miss U b i) ≤ fees U i m + 2*total M (miss T a 0)

theorem pair (e : Linked T U) (x : Capacity T) (y : Capacity U) : ∃ a b, Paired T U a b := by
  obtain ⟨a,f⟩ := exists_best T
  have p : Pins T a := ⟨fun _ hx hp => f.keep x hx hp⟩
  have cap := adjust_capacity e p y
  obtain ⟨b,s⟩ := exists_best (adjust e a)
  have r : Pins (adjust e a) b := ⟨fun _ hx hp => s.keep cap hx hp⟩
  refine ⟨a,b,p,adjust_pins e p r,?_,fun _ ik _ labels => f.paid ik labels,
    fun _ ik _ labels new => right_bound e s ik labels new⟩
  intro t ht
  have q := s.fixed (Nat.zero_le _) (exact_root e a) t ht
  rw [same_group] at q
  rw [e.group]
  exact q

#print axioms pair
end MultiMatch
