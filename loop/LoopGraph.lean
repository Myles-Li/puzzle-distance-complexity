-- SPDX-License-Identifier: MIT
-- 直接由输入图生成各顶点的边关联位和私有补位。
import LoopBasic
namespace LoopLock

def privateSlots (v : Int) : Nat → List Slot
  | 0 => []
  | k+1 => (v,v)::privateSlots v k

def pad (es : List Slot) (cap : Nat) : List Int → List Slot
  | [] => []
  | v::vs => privateSlots v ((cap : Int) - degree es v).toNat ++ pad es cap vs

def slots (vs : List Int) (es : List Slot) (cap : Nat) : List Slot := es ++ pad es cap vs

theorem private_len (v : Int) (k : Nat) :
    (privateSlots v k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [privateSlots,ih]

theorem pad_len {vs : List Int} {es : List Slot} {cap : Nat}
    (bound : ∀ v, v ∈ vs → degree es v ≤ (cap : Int)) :
    ((pad es cap vs).length : Int) + isum (degree es) vs = (vs.length : Int)*cap := by
  induction vs with
  | nil => simp [pad,isum]
  | cons v vs ih =>
    have e := ih (fun i hi => bound i (List.mem_cons.mpr (Or.inr hi)))
    have a := bound v (List.mem_cons_self _ _)
    have h := Int.toNat_of_nonneg (show 0 ≤ (cap : Int)-degree es v by omega)
    rw [pad,List.length_append,private_len,isum,List.length_cons,Nat.succ_eq_add_one,
        Int.ofNat_add,Int.ofNat_add,Int.add_mul,Int.ofNat_one,Int.one_mul]
    omega

theorem slots_size {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) :
    (slots vs es cap).length + es.length = vs.length * cap := by
  have u := pad_len g.degree_bound
  rw [handshake g] at u
  rw [slots,List.length_append]
  omega

theorem private_degree (v u : Int) (k : Nat) :
    degree (privateSlots v k) u = if u=v then (k : Int) else 0 := by
  unfold degree
  induction k with
  | zero => simp [privateSlots,isum]
  | succ k ih =>
    rw [privateSlots,isum,ih]
    by_cases h : u=v <;> simp [bit,h,Int.add_comm]

theorem total_private {vs : List Int} {es : List Slot} {cap : Nat}
    (diff : distinct vs)
    (bound : ∀ v, v ∈ vs → degree es v ≤ (cap : Int)) (u : Int) :
    degree (pad es cap vs) u = if u ∈ vs then (cap : Int)-degree es u else 0 := by
  induction vs with
  | nil => simp [pad,degree,isum]
  | cons v vs ih =>
    have e := ih diff.2 (fun i hi => bound i (List.mem_cons.mpr (Or.inr hi)))
    have b := bound v (List.mem_cons_self _ _)
    have h := Int.toNat_of_nonneg (show 0 ≤ (cap : Int)-degree es v by omega)
    rw [pad]
    have pw := private_degree v u ((cap : Int)-degree es v).toNat
    unfold degree at e h pw ⊢
    rw [isum_cat,pw,e]
    by_cases q : u=v
    · subst u; simp [diff.1,h]
    · simp [q]

theorem slots_degree {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) {u : Int} (hu : u ∈ vs) :
    degree (slots vs es cap) u = (cap : Int) := by
  have e := total_private g.points g.degree_bound u
  rw [if_pos hu] at e
  unfold degree at e ⊢
  rw [slots,isum_cat,e]
  omega

def shared (u v : Int) (s : Slot) : Int :=
  if bit u s=1 ∧ bit v s=1 then 1 else 0

def edgeWeight (es : List Slot) (u v : Int) : Int := if adjacent es u v then 1 else 0

theorem bit_one (u : Int) (s : Slot) : bit u s = 1 ↔ u=s.1 ∨ u=s.2 := by
  by_cases e : u=s.1 ∨ u=s.2
  · rw [bit,if_pos e]; exact iff_of_true rfl e
  · rw [bit,if_neg e]; exact iff_of_false (by decide) e

theorem shared_iff {u v : Int} (ne : u ≠ v) (s : Slot) :
    (bit u s=1 ∧ bit v s=1) ↔ ((u,v)=s ∨ (v,u)=s) := by
  obtain ⟨i,j⟩ := s
  simp only [bit_one,Prod.mk.injEq]
  constructor
  · rintro ⟨a|a,b|b⟩
    · exact False.elim (ne (a.trans b.symm))
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨b,a⟩
    · exact False.elim (ne (a.trans b.symm))
  · rintro (⟨a,b⟩ | ⟨b,a⟩)
    · exact ⟨Or.inl a,Or.inr b⟩
    · exact ⟨Or.inr a,Or.inl b⟩

theorem private_shared (w : Int) (k : Nat) {u v : Int} (ne : u ≠ v) :
    isum (shared u v) (privateSlots w k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [privateSlots,isum,ih]
    have he : ¬ (bit u (w,w) = 1 ∧ bit v (w,w) = 1) := by
      simp [bit]
      intro h k
      exact ne (h.trans k.symm)
    simp [shared,he]

theorem pad_shared (vs : List Int) (es : List Slot) (cap : Nat)
    {u v : Int} (ne : u ≠ v) :
    isum (shared u v) (pad es cap vs) = 0 := by
  induction vs with
  | nil => rfl
  | cons w vs ih =>
    rw [pad,isum_cat,private_shared _ _ ne,ih,Int.add_zero]

theorem edge_shared {es : List Slot} (simple : noRepeat es) {u v : Int} (ne : u ≠ v) :
    isum (shared u v) es = edgeWeight es u v := by
  induction es with
  | nil => simp [isum,edgeWeight,adjacent]
  | cons s es ih =>
    rw [isum,ih simple.2]
    have e : adjacent (s::es) u v ↔ ((u,v)=s ∨ (v,u)=s) ∨ adjacent es u v := by
      unfold adjacent
      simp [or_assoc,or_comm,or_left_comm]
    have eq := shared_iff ne s
    by_cases h : (u,v)=s ∨ (v,u)=s
    · have no : ¬adjacent es u v := by
        intro ha
        cases h with
        | inl hh => subst s; exact simple.1 ha
        | inr hh => subst s; exact simple.1 (Or.symm ha)
      simp [shared,edgeWeight,(eq.mpr h),e.mpr (Or.inl h),no]
    · have no : ¬ (bit u s = 1 ∧ bit v s = 1) := fun he => h (eq.mp he)
      simp [shared,edgeWeight,no,e,h]

theorem slots_shared {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) {u v : Int} (ne : u ≠ v) :
    isum (shared u v) (slots vs es cap) = edgeWeight es u v := by
  rw [slots,isum_cat,edge_shared g.simple ne,pad_shared _ _ _ ne,Int.add_zero]

#print axioms slots_size
#print axioms slots_degree
#print axioms slots_shared
end LoopLock

namespace LoopLock

def entry (ss : List Slot) (f : Slot → Int) (k : Nat) : Int :=
  match ss.get? k with
  | none => 0
  | some s => f s

def vec (n : Int) (ss : List Slot) (v c : Int) : Int :=
  entry ss (bit v) (c%n).toNat

def periodic (n : Int) (y : Int → Int) : Prop := ∀ c, y (c%n) = y c

def binary (y : Int → Int) : Prop := ∀ c, y c=0 ∨ y c=1

def weight (n : Int) (y : Int → Int) : Int := total n.toNat (fun c => norm (y c))

def delta (n : Int) (a b : Int → Int) : Int :=
  total n.toNat (fun c => norm (a c-b c))

def zeroVec (_ : Int) : Int := 0

theorem binary_zero : binary zeroVec := fun _ => Or.inl rfl
theorem period_zero (n : Int) : periodic n zeroVec := fun _ => rfl

theorem vec_period (n : Int) (ss : List Slot) (v : Int) : periodic n (vec n ss v) := by
  intro c; simp [vec,Int.emod_emod]

theorem vec_binary (n : Int) (ss : List Slot) (v : Int) : binary (vec n ss v) := by
  intro c
  unfold vec entry
  cases ss.get? (c%n).toNat with
  | none => exact Or.inl rfl
  | some s => exact binary_bit _ _

theorem entry_none {ss : List Slot} {k : Nat} (ge : ss.length ≤ k)
    (f : Slot → Int) : entry ss f k = 0 := by
  induction ss generalizing k with
  | nil => cases k <;> rfl
  | cons s ss ih =>
    cases k with
    | zero => simp at ge
    | succ k => exact ih (by simp at ge; omega)

theorem entry_total {ss : List Slot} {k : Nat} (ge : ss.length ≤ k)
    (f : Slot → Int) :
    total k (fun c => entry ss f c.toNat) = isum f ss := by
  induction ss generalizing k with
  | nil =>
    have e : (fun c : Int => entry [] f c.toNat) = fun _ => 0 := by
      funext c
      exact entry_none (by simp) _
    rw [e,total_zero,isum]
  | cons s ss ih =>
    cases k with
    | zero => simp at ge
    | succ k =>
      rw [total_shift,isum]
      change f s + _ = _
      have e : total k (fun i => entry (s::ss) f (i+1).toNat) =
          total k (fun i => entry ss f i.toNat) := by
        apply total_ext
        intro i hi _
        rw [Int.toNat_add hi (by decide)]
        rfl
      rw [e, ih (by simp at ge; omega)]

theorem total_entry {n : Int} {ss : List Slot} (ge : (ss.length : Int) ≤ n)
    (f : Slot → Int) :
    total n.toNat (fun c => entry ss f (c%n).toNat) = isum f ss := by
  have h := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  rw [←entry_total (k:=n.toNat) (ss:=ss) (by omega)]
  apply total_ext
  intro c hl hu
  rw [h] at hu
  rw [Int.emod_eq_of_lt hl hu]

theorem vec_mass (n : Int) (ss : List Slot) {rs : List Int} {own : Int → Int}
    (diff : distinct (rs.map own)) (c : Int) :
    mass (fun r => vec n ss (own r) c) rs ≤ 2 := by
  have e : mass (fun r => vec n ss (own r) c) rs =
      isum (fun v => vec n ss v c) (rs.map own) := by
    clear diff
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [mass,List.map_cons,isum,ih]
      have h := vec_binary n ss (own r) c
      have z : norm (vec n ss (own r) c)=vec n ss (own r) c := by
        unfold norm
        rw [if_pos (by omega)]
      rw [z]
  rw [e]
  unfold vec entry
  cases ss.get? (c%n).toNat with
  | none => simp [isum_const]
  | some s => exact bit_sum_le diff s

theorem vec_weight {n : Int} {ss : List Slot} (ge : (ss.length : Int) ≤ n)
    (v : Int) : weight n (vec n ss v) = degree ss v := by
  unfold weight degree
  rw [←total_entry ge]
  apply total_ext
  intro i _ _
  change norm (vec n ss v i)=vec n ss v i
  have u := vec_binary n ss v i
  unfold norm
  rw [if_pos (by omega)]

theorem norm_delta_bit (a b : Int) (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1) :
    norm (a-b) = a+b-2*(if a=1 ∧ b=1 then 1 else 0) := by
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b <;> decide

theorem vec_distance {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n)
    {u v : Int} (hu : u ∈ vs) (hv : v ∈ vs) (ne : u ≠ v) :
    delta n (vec n (slots vs es cap) u) (vec n (slots vs es cap) v)
      = 2*(cap : Int)-2*edgeWeight es u v := by
  let ss := slots vs es cap
  let f := fun c : Int => entry ss (shared u v) (c%n).toNat
  have e : total n.toNat (fun c =>
      norm (vec n ss u c-vec n ss v c)+2*f c) =
      total n.toNat (fun c => vec n ss u c+vec n ss v c) := by
    apply total_ext
    intro c _ _
    rw [norm_delta_bit _ _ (vec_binary n ss u c) (vec_binary n ss v c)]
    dsimp only [vec,f,entry]
    cases ss.get? (c%n).toNat with
    | none => simp
    | some s => simp only [shared]; omega
  rw [total_add,total_double,total_add] at e
  have a : total n.toNat f = edgeWeight es u v :=
    (total_entry ge _).trans (slots_shared g ne)
  have b : total n.toNat (vec n ss u) = (cap : Int) :=
    (total_entry ge _).trans (slots_degree g hu)
  have c : total n.toNat (vec n ss v) = (cap : Int) :=
    (total_entry ge _).trans (slots_degree g hv)
  rw [a,b,c] at e
  change total n.toNat (fun c => norm (vec n ss u c-vec n ss v c)) = _
  omega

theorem delta_zero (n : Int) (y : Int → Int) :
    delta n zeroVec y = weight n y := by
  apply total_ext
  intro i _ _
  unfold zeroVec norm
  split <;> split <;> omega

-- 有效列取标准的整数初段。
def indices : Nat → List Int
  | 0 => []
  | k+1 => (k : Int)::indices k

theorem indices_len (k : Nat) : (indices k).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [indices,ih]

theorem indices_mem (k : Nat) (a : Int) :
    a ∈ indices k ↔ 0 ≤ a ∧ a < (k : Int) := by
  induction k with
  | zero => simp [indices]; omega
  | succ k ih => rw [indices,List.mem_cons,ih]; omega

theorem vec_off {n : Int} (hn : 0 < n) (ss : List Slot) (v c : Int)
    (ha : avoid n c (indices ss.length)) : vec n ss v c = 0 := by
  have h := Int.emod_nonneg c (show n≠0 by omega)
  have e := Int.toNat_of_nonneg h
  have stop : ¬ c%n < (ss.length : Int) := by
    intro lt
    exact ha _ ((indices_mem _ _).mpr ⟨h,lt⟩) (Int.emod_emod _ _).symm
  exact entry_none (by omega) _

#print axioms vec_distance
#print axioms vec_mass
end LoopLock
