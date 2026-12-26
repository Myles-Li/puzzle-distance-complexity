-- 单次有限区间从末到首滑动，含跳交点与按需补换。证明真实滑步的全点效应。
import sparse.SlideNet
import sparse.BoundedLines
namespace SlideNet
open SlideCore SharedLine

variable {n K S : Nat} {safe : Cell → Prop} {A B C : Board}

def stepPrice (K S : Nat) (x y p : Cell) : Nat :=
  (if p = x then 0 else K*S) + (if dist y x = 1 then 1 else K*10)

structure Layer (safe : Cell → Prop) (x y p : Cell) (A C : Board) : Prop where
  back : C x = A y
  send : C y = A p
  save : p ≠ x → C p = A x
  keep : ∀ z, safe z → z ≠ x → z ≠ y → z ≠ p → C z = A z

-- x 为上一线格，y 是空格当前格，p 为要发出的牌所在格，允许 p=x。
theorem local_step (jumpable : BlankJump K) (pair : DoubleSwap K)
    {x y p : Cell} (sx : safe x) (sy : safe y) (sp : safe p)
    (ix : inside n x) (iy : inside n y) (xy : x ≠ y) (py : p ≠ y)
    (cross : dist y x ≠ 1 → Aux n safe y x 10)
    (load : p ≠ x → Aux3 n safe y x p S) (A : Board) :
    ∃ C, Run n A C y x (stepPrice K S x y p) ∧ Layer safe x y p A C := by
  have h0 : ∃ B, Run n A B y y (if p = x then 0 else K*S) ∧ Clean safe (swap x p A) B := by
    by_cases e : p = x
    · subst p
      refine ⟨A,.stop iy,?_⟩
      intro z _
      simp [swap,exchange]
      split <;> simp_all
    · rw [if_neg e]
      exact local_pair pair sy sx sp (Ne.symm xy) (Ne.symm py) (Ne.symm e) (load e) A
  obtain ⟨B,r0,hb⟩ := h0
  have h1 : ∃ C, Run n B C y x (if dist y x = 1 then 1 else K*10) ∧
      Clean safe (swap y x B) C := by
    by_cases e : dist y x = 1
    · rw [if_pos e]
      exact ⟨_,Run.single _ iy ix e,fun _ _ => rfl⟩
    rw [if_neg e]
    exact local_jump jumpable sy sx (Ne.symm xy) (cross e) B
  obtain ⟨C,r1,hc⟩ := h1
  refine ⟨C,r0.trans r1,?_,?_,?_,?_⟩
  · rw [hc x sx,sw_other,hb y sy,sw_fixed _ (Ne.symm xy) (Ne.symm py)]
  · rw [hc y sy,sw_self,hb x sx,sw_self]
  · intro ne
    rw [hc p sp,sw_fixed _ py ne,hb p sp,sw_other]
  · intro z hz zx zy zp
    rw [hc z hz,sw_fixed _ zy zx,hb z hz,sw_fixed _ zx zp]

abbrev Wire := Nat → Cell

def partialCost (K S : Nat) (w p : Wire) (a e : Nat) :=
  total e (fun i => if i < a then 0 else stepPrice K S (w i) (w (i+1)) (p i))

theorem emptyCost (K S : Nat) (w p : Wire) (a : Nat) :
    partialCost K S w p a a = 0 := by
  have q : partialCost K S w p a a ≤ total a (fun _ => 0) := by
    apply total_mono
    intro i hi
    rw [if_pos hi]
    omega
  rw [zero_total] at q
  omega

theorem extendCost (K S : Nat) (w p : Wire) {a e : Nat} (ae : a < e) :
    partialCost K S w p a e = partialCost K S w p (a+1) e +
      stepPrice K S (w a) (w (a+1)) (p a) := by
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

structure Layout (n S : Nat) (safe : Cell → Prop) (r : Cell)
    (w p : Wire) (a e : Nat) : Prop where
  sr : safe r
  sw : ∀ i, a ≤ i → i ≤ e → safe (w i)
  iw : ∀ i, a ≤ i → i ≤ e → inside n (w i)
  sp : ∀ i, a ≤ i → i < e → safe (p i)
  rw : ∀ i, a ≤ i → i ≤ e → r ≠ w i
  rp : ∀ i, a ≤ i → i < e → r ≠ p i
  ww : ∀ i j, a ≤ i → i ≤ e → a ≤ j → j ≤ e → i ≠ j → w i ≠ w j
  pw : ∀ i j, a ≤ i → i < e → a ≤ j → j ≤ e → i ≠ j → p i ≠ w j
  pp : ∀ i j, a ≤ i → i < e → a ≤ j → j < e → i ≠ j → p i ≠ p j
  terminal : Aux n safe r (w e) S
  cross : ∀ i, a ≤ i → i < e → dist (w (i+1)) (w i) ≠ 1 → Aux n safe (w (i+1)) (w i) 10
  load : ∀ i, a ≤ i → i < e → p i ≠ w i → Aux3 n safe (w (i+1)) (w i) (p i) S

structure Sweep (safe : Cell → Prop) (r : Cell) (w p : Wire) (a e : Nat)
    (A C : Board) : Prop where
  first : C (w a) = A r
  last : C r = A (w e)
  send : ∀ i, a ≤ i → i < e → C (w (i+1)) = A (p i)
  save : ∀ i, a ≤ i → i < e → p i ≠ w i → C (p i) = A (w i)
  keep : ∀ z, safe z → z ≠ r → (∀ i, a ≤ i → i ≤ e → z ≠ w i) →
    (∀ i, a ≤ i → i < e → z ≠ p i) → C z = A z

variable {r : Cell} {w p : Wire} {a e : Nat}

theorem Layout.tail (g : Layout n S safe r w p a e) :
    Layout n S safe r w p (a+1) e := by
  constructor
  · exact g.sr
  · exact fun i l => g.sw i (by omega)
  · exact fun i l => g.iw i (by omega)
  · exact fun i l => g.sp i (by omega)
  · exact fun i l => g.rw i (by omega)
  · exact fun i l => g.rp i (by omega)
  · exact fun i j l h m => g.ww i j (by omega) h (by omega)
  · exact fun i j l h m => g.pw i j (by omega) h (by omega)
  · exact fun i j l h m => g.pp i j (by omega) h (by omega)
  · exact g.terminal
  · exact fun i h => g.cross i (by omega)
  · exact fun i h => g.load i (by omega)

theorem Sweep.extend (g : Layout n S safe r w p a e) (lt : a < e)
    (h : Sweep safe r w p (a+1) e A B)
    (z : Layer safe (w a) (w (a+1)) (p a) B C) :
    Sweep safe r w p a e A C := by
  constructor
  · exact z.back.trans h.first
  · rw [z.keep r g.sr (g.rw a (by omega) (by omega))
      (g.rw (a+1) (by omega) (by omega)) (g.rp a (by omega) lt),h.last]
  · intro i lo hi
    by_cases eq : i = a
    · subst i
      rw [z.send]
      apply h.keep _ (g.sp a (by omega) lt) (Ne.symm (g.rp a (by omega) lt))
      · intro j l u; exact g.pw a j (by omega) lt (by omega) u (by omega)
      · intro j l u; exact g.pp a j (by omega) lt (by omega) u (by omega)
    rw [z.keep _ (g.sw (i+1) (by omega) (by omega))
      (g.ww (i+1) a (by omega) (by omega) (by omega) (by omega) (by omega))
      (g.ww (i+1) (a+1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (Ne.symm (g.pw a (i+1) (by omega) lt (by omega) (by omega) (by omega)))]
    exact h.send i (by omega) hi
  · intro i lo hi ne
    by_cases eq : i = a
    · subst i
      rw [z.save ne]
      apply h.keep _ (g.sw a (by omega) (by omega))
        (Ne.symm (g.rw a (by omega) (by omega)))
      · intro j l u; exact g.ww a j (by omega) (by omega) (by omega) u (by omega)
      · intro j l u; exact Ne.symm (g.pw j a (by omega) u (by omega) (by omega) (by omega))
    have e2 : p i ≠ w (a+1) := by
      by_cases e : i = a+1
      · subst i; exact ne
      exact g.pw i (a+1) lo hi (by omega) (by omega) e
    rw [z.keep _ (g.sp i lo hi) (g.pw i a lo hi (by omega) (by omega) eq)
      e2 (g.pp i a lo hi (by omega) lt eq)]
    exact h.save i (by omega) hi ne
  · intro q good qr qw qp
    rw [z.keep q good (qw a (by omega) (by omega)) (qw (a+1) (by omega) (by omega))
      (qp a (by omega) lt)]
    exact h.keep q good qr (fun i l => qw i (by omega)) (fun i l => qp i (by omega))

theorem sweep_run (jumps : BlankJump K) (pair : DoubleSwap K)
    (g : Layout n S safe r w p a e) (le : a ≤ e) (A : Board) :
    ∃ B, Run n A B r (w a) (K*S + partialCost K S w p a e) ∧
      Sweep safe r w p a e A B := by
  suffices h : ∀ m a, a+m=e → Layout n S safe r w p a e →
      ∃ B, Run n A B r (w a) (K*S + partialCost K S w p a e) ∧
        Sweep safe r w p a e A B by
    exact h (e-a) a (by omega) g
  intro m
  induction m with
  | zero =>
    intro i ie G
    have eq : i = e := by omega
    subst i
    obtain ⟨B,run,eff⟩ := local_jump jumps G.sr (G.sw e (by omega) (by omega))
      (G.rw e (by omega) (by omega)) G.terminal A
    rw [emptyCost,Nat.add_zero]
    refine ⟨B,run,?_,?_,?_,?_,?_⟩
    · rw [eff _ (G.sw e (by omega) (by omega)),sw_other]
    · rw [eff _ G.sr,sw_self]
    · intro j h h'; omega
    · intro j h h'; omega
    · intro z sz zr zw _
      rw [eff z sz,sw_fixed _ zr (zw e (by omega) (by omega))]
  | succ m ih =>
    intro i ie G
    have lt : i < e := by omega
    obtain ⟨B,r0,eff⟩ := ih (i+1) (by omega) G.tail
    obtain ⟨C,r1,layer⟩ := local_step jumps pair
      (G.sw i (by omega) (by omega)) (G.sw (i+1) (by omega) (by omega))
      (G.sp i (by omega) lt) (G.iw i (by omega) (by omega))
      (G.iw (i+1) (by omega) (by omega))
      (G.ww i (i+1) (by omega) (by omega) (by omega) (by omega) (by omega))
      (G.pw i (i+1) (by omega) lt (by omega) (by omega) (by omega))
      (G.cross i (by omega) lt) (G.load i (by omega) lt) B
    rw [extendCost K S w p lt, ← Nat.add_assoc]
    exact ⟨C,r0.trans r1,eff.extend G lt layer⟩

#print axioms sweep_run
end SlideNet
