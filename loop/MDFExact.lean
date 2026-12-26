-- SPDX-License-Identifier: MIT
-- 命中所有组且恰选 n 个左点时，每个变量的两个值恰选其一。
import MDFLift
namespace MDFlow.Bip.Source
open DirectedTRVB
variable {I J : Type} (F : Triple I J)

def both (s : Token I → Bool) (i : I) := s (i,false) && s (i,true)

theorem balance (s : Token I → Bool) (h : ∀ i,s (i,false)=true ∨ s (i,true)=true) :
    pop (tokens F).seq (fun x => !s x)+pop F.atoms.seq (both s)=n F := by
  change pop (gather (fun i => [(i,false),(i,true)]) F.atoms.seq) _ + _ = F.atoms.seq.length
  generalize F.atoms.seq=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [gather,pop_cat]
    have a := h x
    unfold pop at ih ⊢
    unfold both at ih ⊢
    cases u : s (x,false) <;> cases v : s (x,true) <;>
      simp [u,v,List.filter_cons] at a ⊢ <;> omega

theorem complement (s : Token I → Bool) (h : Covers F s) :
    pop (tokens F).seq (fun x => !s x)=n F ↔ choose (decode s)=s := by
  have d := balance F s h.1
  constructor
  · intro a
    have z := (pop_zero F.atoms (both s)).mp (by omega)
    funext v
    obtain ⟨i,b⟩ := v
    have w := h.1 i
    have t := z i
    cases e : s (i,false) <;> cases f : s (i,true) <;> cases b <;>
      simp [choose,decode,both,e,f] at w t ⊢
  intro u
  have a : pop F.atoms.seq (both s)=0 := by
    apply (pop_zero _ _).mpr
    intro i
    have e := congrFun u (i,false)
    cases v : s (i,true) <;> cases w : s (i,false) <;>
      simp [choose,decode,both,v,w] at e ⊢
  omega

variable [DecidableEq I] [DecidableEq J]

theorem precise (s : Token I → Bool) :
    degree F s=n F ↔ Covers F s ∧ choose (decode s)=s := by
  unfold degree
  constructor
  · intro a
    have z : pop (groups F).seq (missing F s)=0 := by
      by_cases e : pop (groups F).seq (missing F s)=0
      · exact e
      have t := Nat.mul_le_mul_left (n F+1)
        (show 1≤pop (groups F).seq (missing F s) by omega)
      rw [Nat.mul_one] at t
      omega
    have h := (full F s).mp z
    rw [z,Nat.mul_zero,Nat.add_zero] at a
    exact ⟨h,(complement F s h).mp a⟩
  rintro ⟨h,a⟩
  rw [(full F s).mpr h,Nat.mul_zero,Nat.add_zero]
  exact (complement F s h).mpr a

def atDigit := digit (base F) (n F) (number (graph F))

theorem fits : (allBits (tokens F)).seq.length<base F := by
  change (bits (tokens F).seq).length<2^(2*n F+1)
  rw [bits_len,tokens,double_size]
  change 2^(2*n F)<2^(2*n F).succ
  rw [Nat.pow_succ]
  have p : 0<2^(2*n F) := Nat.pow_pos (by decide)
  omega

theorem level_count : Card (fun s => degree F s=n F) (atDigit F) := by
  refine ⟨level (degree F) (n F) (allBits (tokens F)).seq,
    apart_keep (allBits _).clean _,?_,?_⟩
  · intro s
    simp [level,List.mem_filter,(allBits (tokens F)).every]
  · rw [atDigit,power_sum]
    exact (recover_digit _ _ _ _ (fits F)).symm

theorem count : Card (Satisfies F) (atDigit F) := by
  apply transfer (level_count F) decode choose
  · intro s a
    obtain ⟨h,e⟩ := (precise F s).mp a
    exact ⟨(satisfied F _).mp (by rw [e]; exact h),e⟩
  · intro f a
    exact ⟨(precise F _).mpr ⟨(satisfied F f).mpr a,by rw [decode_choose]⟩,decode_choose f⟩

#print axioms precise
#print axioms count
end MDFlow.Bip.Source
