-- SPDX-License-Identifier: MIT
-- 可执行见证。递推布尔位记录前缀是否仍匹配，拆句位记录是否需要由后半句作证。
import LoopQGDef
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}

abbrev Val := Int → Bool

def holds (v : Val) (c : Clause) := ∃ p, p∈c ∧ v p.1=p.2
def satBit (v : Val) : Clause → Bool
  | [] => false
  | p::c => decide (v p.1=p.2) || satBit v c

theorem holds_cons (v : Val) (p : Literal) (c : Clause) :
    holds v (p::c) ↔ v p.1=p.2 ∨ holds v c := by
  constructor
  · rintro ⟨t,m,e⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl e
    exact .inr ⟨t,m,e⟩
  rintro (a|⟨t,m,e⟩)
  · exact ⟨p,List.mem_cons_self _ _,a⟩
  exact ⟨t,List.mem_cons_of_mem _ m,e⟩

theorem satBit_iff (v : Val) (c : Clause) : satBit v c=true ↔ holds v c := by
  induction c with
  | nil => simp [holds,satBit]
  | cons p c ih => rw [satBit,Bool.or_eq_true,decide_eq_true_eq,ih,holds_cons]

theorem valid_cons (v : Val) (c : Clause) (cs : Raw) :
    Valid (c::cs) v ↔ holds v c ∧ Valid cs v := by
  constructor
  · intro h
    exact ⟨h _ (List.mem_cons_self _ _),fun t m => h t (List.mem_cons_of_mem _ m)⟩
  rintro ⟨a,b⟩ t m
  rcases List.mem_cons.mp m with rfl|m
  · exact a
  exact b t m

theorem valid_cat (v : Val) (cs ds : Raw) :
    Valid (cs++ds) v ↔ Valid cs v ∧ Valid ds v :=
  ⟨fun h => ⟨fun c m => h c (mem_cat.mpr (.inl m)),fun c m => h c (mem_cat.mpr (.inr m))⟩,
    fun h c m => (mem_cat.mp m).elim (h.1 c) (h.2 c)⟩

theorem holds_lift (q r : Nat) (v : Val) (c : Clause) :
    holds v (c.map (liftLit q r)) ↔ holds (fun z => v (orig q r z)) c := by
  induction c with
  | nil => simp [holds]
  | cons p c ih => rw [List.map_cons,holds_cons,holds_cons,ih]; exact Iff.rfl

theorem holds_split (v : Val) (c : Clause) :
    holds v c ↔ holds v (c.take 1) ∨ holds v (c.drop 1) := by
  cases c with
  | nil => simp [holds]
  | cons p c =>
    rw [holds_cons]
    simp [holds]

def passed (y : Word (width q r)) : Nat → Bool
  | 0 => true
  | k+1 => passed y k && decide (token y k=mark r k)

theorem passed_iff (y : Word (width q r)) (k : Nat) :
    passed y k=true ↔ ∀ j, j<k → token y j=mark r j := by
  induction k with
  | zero => simp [passed]; intro j h; omega
  | succ k ih =>
    rw [passed,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨a,b⟩ j m
      by_cases h : j=k
      · subst j; exact b
      exact a j (by omega)
    exact fun h => ⟨fun j m => h j (by omega),h k (by omega)⟩

def fill (x : Word q) (z : Int) :=
  if h : 0≤z ∧ z<(q : Int) then x ⟨z.toNat,(Int.toNat_lt h.1).mpr h.2⟩ else false

theorem fill_ok (x : Word q) (i : Fin q) : fill x i.val=x i := by
  rw [fill,dif_pos (by omega)]
  rfl

def pick (cs : Raw) (v : Val) (on : Bool) (j : Nat) :=
  match cs.get? j with
  | none => false
  | some c => on && satBit v (c.drop 1)

def pack (y : Word (width q r)) (v : Val) (g s : Nat → Bool) (z : Int) : Bool :=
  if z<0 then
    if (-z)%3=0 then v (z/3)
    else if (-z)%3=1 then g ((-z)/3).toNat else s ((-z)/3).toNat
  else if z<q then v z
  else if z<width q r then token y (z-q).toNat else v (z-2*(r:Int))

variable (y : Word (width q r)) (v : Val) (g s : Nat → Bool)

theorem pack_orig (z : Int) : pack y v g s (orig q r z)=v z := by
  unfold orig pack width
  split
  · rw [if_pos (by omega),if_pos (by omega),show 3*z/3=z by omega]
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  congr 1
  omega

theorem pack_flag (j : Nat) : pack y v g s (flag j)=g j := by
  unfold pack flag
  rw [if_pos (by omega),if_neg (by omega),if_pos (by omega)]
  rw [show -(-3*(j:Int)-1)/3=(j:Int) by omega]
  rfl

theorem pack_helper (j : Nat) : pack y v g s (helper j)=s j := by
  unfold pack helper
  rw [if_pos (by omega),if_neg (by omega),if_neg (by omega)]
  rw [show -(-3*(j:Int)-2)/3=(j:Int) by omega]
  rfl

theorem pack_token (j : Nat) (lt : j<2*r) :
    pack y v g s (guardBit q j)=token y j := by
  unfold pack guardBit width
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  rw [show ((q+j : Nat):Int)-q=(j:Int) by omega]
  rfl

theorem pack_input (e : ∀ i : Fin q, v i.val=read y i) (i : Fin (width q r)) :
    pack y v g s i.val=y i := by
  by_cases h : i.val<q
  · let j : Fin q := ⟨i.val,h⟩
    have t := pack_orig y v g s j.val
    rw [orig_low,e] at t
    exact t
  have w := i.isLt
  unfold width at w
  have h' : i.val-q<2*r := by omega
  have t := pack_token y v g s _ h'
  rw [token,dif_pos h'] at t
  have a : guardBit q (i.val-q)=i.val := by unfold guardBit; omega
  have b : high q (r:=r) ⟨i.val-q,h'⟩=i := Fin.ext (by simp [high]; omega)
  rw [a,b] at t
  exact t

def witness (cs : Raw) (y : Word (width q r)) (v : Val) :=
  pack y v (passed y) (pick cs v (passed y (2*r)))

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.pack_orig
#print axioms LoopLock.Quant.Guard.pack_input

