-- SPDX-License-Identifier: MIT
-- 两非负列支集互斥时，从正列减去负列，逐次的绝对值距离保持不变。
import LoopQSBase
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool} {n : Int}

def orthant (a b : Int) : Prop := 0≤a ∧ 0≤b ∧ (a=0 ∨ b=0)

theorem head_orthant (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (i : I) (u : Int) :
    orthant (lamp (G.headL x i) u) (lamp (G.headR x i) u) := by
  have a := binary_bit u (G.headL x i)
  have b := binary_bit u (G.headR x i)
  unfold lamp
  refine ⟨by omega,by omega,?_⟩
  rcases a with a|a
  · exact .inl a
  rcases b with b|b
  · exact .inr b
  have e := h.notPin i i false
  have f := h.notPin i i true
  have q := apart i
  rw [bit_one] at a b
  cases z : x i with
  | false =>
    simp only [headL,headR,z,Bool.false_eq_true,if_false,or_self] at a b
    exact False.elim (a.elim (fun t => f (t.symm.trans b)) (fun t => q (t.symm.trans b)))
  | true =>
    simp only [headL,headR,z,if_true,or_self] at a b
    exact False.elim (b.elim (fun t => e (t.symm.trans a)) (fun t => q (a.symm.trans t)))

theorem split_norm {a b c d : Int} (u : orthant a b) (v : orthant c d) :
    norm ((a-b)-(c-d))=norm (a-c)+norm (b-d) := by
  unfold orthant at u v
  unfold norm
  split <;> split <;> split <;> omega

theorem orthant_trip {p q : Signal} (cols : ∀ r, orthant (p r) (q r))
    (pi : List Int) {a b : Int} (u : orthant a b) :
    trip (fun r => p r-q r) (a-b) pi=trip p a pi+trip q b pi := by
  induction pi generalizing a b with
  | nil => simpa only [trip,Int.sub_zero] using
      (split_norm u (show orthant 0 0 from by unfold orthant; decide))
  | cons v pi ih =>
    rw [trip,trip,trip,split_norm u (cols v),ih (cols v)]
    omega

theorem lamp_trip (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (i : I) (pi : List Int) :
    trip (G.signedLamp x i) 0 pi=trip (lamp (G.headL x i)) 0 pi+trip (lamp (G.headR x i)) 0 pi :=
  orthant_trip (head_orthant h apart x i) pi (show orthant 0 0 from by unfold orthant; decide)

theorem dark_trip (pi : List Int) : trip zeroVec 0 pi=0 := by
  induction pi with
  | nil => rfl
  | cons _ pi ih =>
    change (0 : Int)+trip zeroVec 0 pi=0
    rw [ih]
    rfl

theorem signal_fold (l : List Signal) (f : Signal → Int) (z : f zeroVec=0)
    {k : Nat} (ge : l.length≤k) :
    total k (fun c => f (signalAt l c.toNat))=isum f l := by
  induction l generalizing k with
  | nil =>
    have e : (fun c : Int => f (signalAt [] c.toNat))=fun _ => 0 := by
      funext _; exact z
    rw [e,total_zero,isum]
  | cons s l ih =>
    cases k with
    | zero => simp at ge
    | succ k =>
      rw [total_shift,isum]
      change f s + _ = _
      have e : total k (fun c => f (signalAt (s::l) (c+1).toNat)) =
          total k (fun c => f (signalAt l c.toNat)) := by
        apply total_ext
        intro c lo _
        rw [Int.toNat_add lo (by decide)]
        rfl
      rw [e,ih (by rw [List.length_cons] at ge; omega)]

theorem signal_trip {l : List Signal} (ge : (l.length : Int)≤n) (pi : List Int) :
    travel n (fun v c => signalAt l (c%n).toNat v) zeroVec pi =
      isum (fun a => trip a 0 pi) l := by
  have nn := Int.toNat_of_nonneg (show 0≤n by omega)
  rw [←signal_fold l (fun a => trip a 0 pi) (dark_trip pi) (k:=n.toNat) (by omega)]
  apply total_ext
  intro c lo hi
  change trip (signalAt l (c%n).toNat) 0 pi = _
  rw [Int.emod_eq_of_lt lo (by omega)]

theorem signal_entry (ss : List Slot) (k : Nat) (v : Int) :
    signalAt (ss.map lamp) k v=entry ss (bit v) k := by
  induction ss generalizing k with
  | nil => cases k <;> rfl
  | cons s ss ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem signed_add_trip (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (l : List I) (pi : List Int) :
    isum (fun a => trip a 0 pi) (G.signedAdd x l)=
      isum (fun a => trip a 0 pi) ((G.addons x l).map lamp) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [signedAdd,addons,twin_heads]
    change _=isum (fun a => trip a 0 pi) (lamp (G.headL x i)::lamp (G.headR x i)::(G.addons x l).map lamp)
    simp only [isum,lamp_trip h apart,dark_trip,ih]
    omega

theorem signed_travel (h : G.Sound) (apart : ∀ i, G.dest i false≠G.dest i true)
    (x : I → Bool) (ge : (G.size : Int)≤n) (pi : List Int) :
    travel n (G.signedVec x n) zeroVec pi=travel n (vec n (G.tabs x)) zeroVec pi := by
  have e : vec n (G.tabs x) =
      (fun v c => signalAt ((G.tabs x).map lamp) (c%n).toNat v) := by
    funext v c; exact (signal_entry _ _ _).symm
  have f := signal_trip (l:=G.signedCols x) (n:=n) (by rw [signedCols_len]; exact ge) pi
  have g := signal_trip (l:=(G.tabs x).map lamp) (n:=n)
    (by rw [List.length_map,tab_len]; exact ge) pi
  unfold signedVec
  rw [e,f,g,signedCols,tabs,List.map_append,isum_cat,isum_cat,signed_add_trip h apart]

end LoopLock.Family.Net
#print axioms LoopLock.Family.Net.orthant_trip
#print axioms LoopLock.Family.Net.signed_travel

