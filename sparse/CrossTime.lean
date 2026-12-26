-- 把多个时段中的等长服务片接成一条时间轴。每个小段的事件数可以不同。
import sparse.CrossClock
namespace RatedLine.Cross
open TimedDrain
variable {h J q H D r p a i t j c b k L : Nat} {e : Spec} {d : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest}

def Asc (tick : Dest) := ∀ u v, u≤v → tick u≤tick v

def piece (h J q a t : Nat) :=
  (a+t/block h J q)*J+offset h J q+t%block h J q

theorem before (large : h+1≤J) (qh : q≤h) (a t : Nat) :
    piece h J q a t<(a+t/block h J q+1)*J := by
  have rem := Nat.mod_lt t (block_pos large q)
  have cap := offset_end large qh
  rw [piece,Nat.succ_mul];omega

theorem advance_piece (large : h+1≤J) (qh : q≤h) (a t : Nat) :
    piece h J q a t+1≤piece h J q a (t+1) := by
  have left := Nat.div_add_mod t (block h J q)
  have right := Nat.div_add_mod (t+1) (block h J q)
  by_cases eq : t/block h J q=(t+1)/block h J q
  · rw [eq] at left
    rw [piece,piece,eq];omega
  have le : t/block h J q≤(t+1)/block h J q := (Nat.le_div_iff_mul_le (block_pos large q)).mpr
    (Nat.le_trans (Nat.div_mul_le_self t (block h J q)) (Nat.le_succ t))
  have r := Nat.mul_le_mul_right J
    (show a+t/block h J q+1≤a+(t+1)/block h J q by omega)
  have low := before large qh a t
  exact Nat.le_trans low (Nat.le_trans r
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

def edge (tick : Dest) (h J q a : Nat) : Nat → Nat
  | 0 => tick (a*J+offset h J q)
  | t+1 => tick (piece h J q a t+1)

theorem early_edge (large : h+1≤J) (qh : q≤h) (asc : Asc tick) (a t : Nat) :
    edge tick h J q a t≤tick (piece h J q a t) := by
  cases t with
  | zero => simp [edge,piece]
  | succ t => exact asc _ _ (advance_piece large qh _ _)

theorem within (large : h+1≤J) (u : t<need h q) :
    t/block h J q<width h J q :=
  (Nat.div_lt_iff_lt_mul (block_pos large q)).mpr (Nat.lt_of_lt_of_le u (width_covers large q))

theorem edge_end (large : h+1≤J) (qh : q≤h) (asc : Asc tick)
    (eq : a+width h J q≤p) :
    edge tick h J q a (need h q) ≤ tick (p*J) := by
  have u := need_pos h q
  let t := need h q-1
  have plus : need h q=t+1 := (Nat.sub_add_cancel u).symm
  have lt := within large (show t<need h q by omega)
  rw [plus,edge]
  exact asc _ _ (Nat.le_trans (before large qh a t)
    (Nat.mul_le_mul_right J (by omega)))

def Signup (e : Spec) (T : Table) (tick : Dest) (h J q p : Nat) :=
  ∀ a, a<p → ∀ z, z<block h J q →
    let t := a*J+offset h J q+z
    Window e 0 (tick (baseOf h J q a*J+offset h J q)) (tick t) (tick (t+1)-tick t) T

def Enough (s : Strip k L b) (e : Spec) (d tick : Dest) (p J c : Nat) :=
  ∀ t, t<p*J → Plenty s e d (tick t) (tick (t+1)-tick t) c

theorem signed (large : h+1≤J) (_qh : q≤h) (join : Signup e T tick h J q p)
    (starts : ∃ r, a=r*width h J q) (eq : a+width h J q≤p) (u : t<need h q) :
    let j := piece h J q a t
    Window e 0 (tick (a*J+offset h J q)) (tick j) (tick (j+1)-tick j) T := by
  have lt := within large u
  have low := Nat.zero_le (t/block h J q)
  have reg := join (a+t/block h J q) (by omega)
    (t%block h J q) (Nat.mod_lt _ (block_pos large q))
  dsimp only at reg
  rw [base_eq starts (by omega) (by omega)] at reg
  exact reg

theorem packing (large : h+1≤J) (qh : q≤h) (asc : Asc tick)
    (join : Signup e T tick h J q p) (sup : Enough s e d tick p J c)
    (starts : ∃ r, a=r*width h J q) (eq : a+width h J q≤p) (u : i+r≤need h q) :
    Packs s e d T (tick (a*J+offset h J q)) (edge tick h J q a i)
      (edge tick h J q a (i+r)) (r*c) := by
  induction r with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact .start
  | succ r ih =>
    have prev := (ih (by omega)).delay (early_edge large qh asc a (i+r))
    have lt := within large (show i+r<need h q by omega)
    have job := signed large qh join starts eq (show i+r<need h q by omega)
    have endT := Nat.lt_of_lt_of_le (before large qh a (i+r))
      (Nat.mul_le_mul_right J (show a+(i+r)/block h J q+1≤p by omega))
    have ready := Packs.append prev job (sup _ endT)
    rw [Nat.add_sub_of_le (asc _ _ (Nat.le_succ _))] at ready
    rw [Nat.succ_mul,Nat.add_succ]
    exact ready

theorem scheduled (large : h+1≤J) (qh : q≤h) (asc : Asc tick)
    (join : Signup e T tick h J q p) (sup : Enough s e d tick p J c)
    (starts : ∃ r, a=r*width h J q) (eq : a+width h J q≤p)
    (tags : Dense T s h) (entry : ∀ i, i<tick (p*J) → s.first≤d i → s.first≤e i) :
    Session s e d T (tick (a*J+offset h J q)) h (2^q*c)
      (fun u => edge tick h J q a (u*2^q)) := by
  have endT := Nat.le_trans (offset_end large qh) (Nat.le_refl _)
  have step := width_pos h J q
  have de := Nat.mul_le_mul_right J (show a+1≤p by omega)
  rw [Nat.succ_mul] at de
  refine ⟨tags,fun j lt => entry j (Nat.lt_of_lt_of_le lt (asc _ _ (by omega))),?_,?_⟩
  · rw [Nat.zero_mul,edge]
  intro t th
  rw [Nat.succ_mul]
  apply packing large qh asc join sup starts eq
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ th

#print axioms scheduled
end RatedLine.Cross
