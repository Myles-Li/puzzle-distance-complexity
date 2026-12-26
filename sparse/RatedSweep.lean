-- 复用已有单格真实步骤与全段净效应。每个调用槽单独计费。
import sparse.Sweep
namespace Rated
open SlideCore SlideNet SharedLine
variable {r : Cell} {w p : Wire} {a e : Nat} {A B C : Board}
    {n K : Nat} {S : Nat → Nat} {safe : Cell → Prop}

def partialCost (K : Nat) (S : Nat → Nat) (w p : Wire) (a e : Nat) :=
  total e (fun i => if i < a then 0 else stepPrice K (S i) (w i) (w (i+1)) (p i))

theorem emptyCost (K : Nat) (S : Nat → Nat) (w p : Wire) (a : Nat) :
    partialCost K S w p a a = 0 := by
  have q : partialCost K S w p a a ≤ total a (fun _ => 0) := by
    apply total_mono
    intro i hi
    rw [if_pos hi]
    omega
  rw [zero_total] at q
  omega

theorem extendCost (K : Nat) (S : Nat → Nat) (w p : Wire) {a e : Nat} (ae : a < e) :
    partialCost K S w p a e = partialCost K S w p (a+1) e +
      stepPrice K (S a) (w a) (w (a+1)) (p a) := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases q : e = a
    · subst e
      rw [emptyCost]
      have z := emptyCost K S w p a
      unfold partialCost at *
      rw [total, if_neg (by omega : ¬ a < a), z]
    have h := ih (by omega)
    unfold partialCost at *
    rw [total, total]
    rw [if_neg (by omega : ¬ e < a),if_neg (by omega : ¬ e < a+1)]
    omega


theorem sweep_scaled {T W : Nat} (jumps : BlankJump K) (pair : DoubleSwap K)
    (g : Layout n W safe r w p a e) (last : Aux n safe r (w e) T)
    (rate : ∀ i, a ≤ i → i < e → p i ≠ w i → Aux3 n safe (w (i+1)) (w i) (p i) (S i)) (le : a ≤ e) (A : Board) :
    ∃ B, Run n A B r (w a) (K*T + partialCost K S w p a e) ∧
      Sweep safe r w p a e A B := by
  suffices h : ∀ m a, a+m=e → Layout n W safe r w p a e →
      (∀ i, a ≤ i → i < e → p i ≠ w i → Aux3 n safe (w (i+1)) (w i) (p i) (S i)) →
      ∃ B, Run n A B r (w a) (K*T + partialCost K S w p a e) ∧
        Sweep safe r w p a e A B by
    exact h (e-a) a (by omega) g rate
  intro m
  induction m with
  | zero =>
    intro i ie G bill
    have eq : i = e := by omega
    subst i
    obtain ⟨B,run,eff⟩ := local_jump jumps G.sr (G.sw e (by omega) (by omega))
      (G.rw e (by omega) (by omega)) last A
    rw [emptyCost,Nat.add_zero]
    refine ⟨B,run,?_,?_,?_,?_,?_⟩
    · rw [eff _ (G.sw e (by omega) (by omega)),sw_other]
    · rw [eff _ G.sr,sw_self]
    · intro j h h'; omega
    · intro j h h'; omega
    · intro z sz zr zw _
      rw [eff z sz,sw_fixed _ zr (zw e (by omega) (by omega))]
  | succ m ih =>
    intro i ie G bill
    have lt : i < e := by omega
    obtain ⟨B,r0,eff⟩ := ih (i+1) (by omega) G.tail (fun j h => bill j (by omega))
    obtain ⟨C,r1,layer⟩ := local_step jumps pair
      (G.sw i (by omega) (by omega)) (G.sw (i+1) (by omega) (by omega))
      (G.sp i (by omega) lt) (G.iw i (by omega) (by omega))
      (G.iw (i+1) (by omega) (by omega))
      (G.ww i (i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (G.pw i (i+1) (by omega) lt (by omega) (by omega) (by omega))
      (G.cross i (by omega) lt) (bill i (by omega) lt) B
    rw [extendCost K S w p lt, ← Nat.add_assoc]
    exact ⟨C,r0.trans r1,eff.extend G lt layer⟩



end Rated
