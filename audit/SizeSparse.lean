-- SPDX-License-Identifier: MIT
-- 对不限位长 k 的原始一元尺寸门，证明接受与拒绝的指数级注入。
-- 再给出两端的截断变换和稀疏语言的显式编号。
import SizeBoundary
set_option maxHeartbeats 750000
namespace SizeGate
open Mode Threshold
variable {D : Nat → Nat} {p : Poly} {n k m : Nat}

theorem width_at (x b : Nat) (h : x<2^b) : width (2^b+x)=b+1 := by
  have u := width_le (x:=2^b+x) (d:=b+1) (by rw [Nat.pow_succ]; omega) (Nat.succ_pos _)
  apply Nat.le_antisymm u
  have l := in_width (2^b+x)
  apply Nat.le_of_not_gt
  intro bad
  have w := Nat.pow_le_pow_right (by decide : 0<2) (show width (2^b+x)≤b by omega)
  omega

def denseWord (m x : Nat) := encode unary 2 (2^m+x)
theorem dense_yes (h : D 2≤2^m) :
    (∀ x, x<2^m → (denseWord m x).length=m+4 ∧ Gate (threshold D) unary (denseWord m x)) ∧
    (∀ x y, denseWord m x=denseWord m y → x=y) := by
  constructor
  · intro x hx
    unfold denseWord
    rw [unary_len,width_at x m hx]
    constructor
    · omega
    exact (gate_spelling _ _ _).mpr ⟨_,_,by decide,rfl,by unfold threshold; omega⟩
  intro x y e
  have g := congrArg (parse unary) e
  simp only [denseWord,parse_code unary 2 _ (by decide),Option.some.injEq,Prod.mk.injEq] at g
  omega

def badWord (m x : Nat) := (put m x).map Char3.bit
theorem no_cut (x : Bits) : cut (x.map Char3.bit)=none := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [cut,ih]
theorem dense_no (D : Nat → Nat) (m : Nat) :
    (∀ x, (badWord m x).length=m ∧ ¬Gate (threshold D) unary (badWord m x)) ∧
    (∀ x y, x<2^m → y<2^m → badWord m x=badWord m y → x=y) := by
  constructor
  · intro x; simp [badWord,Gate,parse,no_cut]
  intro x y hx hy e
  have g := congrArg suffix e
  simp only [badWord,suffix_code,Option.some.injEq] at g
  exact (put_ok m x hx).symm.trans ((congrArg value g).trans (put_ok m y hy))

def capped (D : Nat → Nat) (p : Poly) : Pred := fun n k => D n≤k ∧ k≤p.eval n
def capWord (p : Poly) (w : Tape) : Tape :=
  match parse unary w with
  | none => []
  | some (n,k) => encode unary n (min k (p.eval n))
def uncapWord (p : Poly) (w : Tape) : Tape :=
  match parse unary w with
  | none => []
  | some (n,k) => if k≤p.eval n then w else []
def Cap (D : Nat → Nat) (p : Poly) : Prop := ∀ n, 2≤n → D n≤p.eval n

theorem to_capped (h : Cap D p) (w : Tape) :
    Gate (threshold D) unary w ↔ Gate (capped D p) unary (capWord p w) := by
  unfold Gate capWord
  cases e : parse unary w with
  | none => rfl
  | some z =>
    obtain ⟨n,k⟩ := z
    have n2 := (parsed_size e).1
    simp only [parse_code unary n _ n2,threshold,capped]
    exact ⟨fun q => ⟨Nat.le_min.mpr ⟨q,h n n2⟩,Nat.min_le_right _ _⟩,
      fun q => Nat.le_trans q.1 (Nat.min_le_left _ _)⟩

theorem from_capped (D : Nat → Nat) (p : Poly) (w : Tape) :
    Gate (capped D p) unary w ↔ Gate (threshold D) unary (uncapWord p w) := by
  unfold Gate uncapWord
  cases e : parse unary w with
  | none => rfl
  | some z =>
    obtain ⟨n,k⟩ := z
    by_cases low : k≤p.eval n
    · simp [low,e,capped,threshold]
    simp [low,capped,parse,cut]

-- 显式编号。只需在长度至多 m 的真例上单射。
def rank (p : Poly) (m : Nat) (w : Tape) :=
  match parse unary w with
  | none => 0
  | some (n,k) => k+(p.eval m+1)*n

theorem rank_ok (p : Poly) (m : Nat) (w : Tape)
    (hw : w.length≤m) (yes : Gate (capped D p) unary w) :
    rank p m w<(p.eval m+1)*(m+1) ∧
    encode unary (rank p m w/(p.eval m+1)) (rank p m w%(p.eval m+1))=w := by
  obtain ⟨n,k,hn,rfl,_,hk⟩ := (gate_spelling _ _ _).mp yes
  rw [unary_len] at hw
  have nm : n≤m := by omega
  have le : k<p.eval m+1 := Nat.lt_succ_of_le (Nat.le_trans hk (p.inc nm))
  simp only [rank,parse_code unary n k hn]
  constructor
  · have u := Nat.mul_le_mul_left (p.eval m+1) nm
    change k+(p.eval m+1)*n < (p.eval m+1)*(m+1)
    rw [Nat.mul_succ]
    omega
  rw [Nat.add_mul_div_left _ _ (Nat.succ_pos _),Nat.div_eq_of_lt le,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt le,Nat.zero_add]

theorem rank_injective (p : Poly) (m : Nat) (w z : Tape)
    (hw : w.length≤m) (hz : z.length≤m)
    (a : Gate (capped D p) unary w) (b : Gate (capped D p) unary z)
    (e : rank p m w=rank p m z) : w=z := by
  have rw0 := (rank_ok p m w hw a).2
  rw [e] at rw0
  exact rw0.symm.trans (rank_ok p m z hz b).2

end SizeGate
#print axioms SizeGate.dense_yes
#print axioms SizeGate.dense_no
#print axioms SizeGate.to_capped
#print axioms SizeGate.from_capped
#print axioms SizeGate.rank_ok
#print axioms SizeGate.rank_injective
