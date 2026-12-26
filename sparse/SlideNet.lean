-- 任意盘上的单步、净交换、换槽和逆行原理。真实滑步语义取自项目根目录。
import SlideCore
namespace SlideNet
open SlideCore

variable {n k : Nat} {a b c s t : Cell} {B C : Board}

theorem sw_self (a b : Cell) (B : Board) : swap a b B a = B b := by
  simp [swap, exchange]

theorem sw_other (a b : Cell) (B : Board) : swap a b B b = B a := by
  by_cases e : b = a <;> simp [swap, exchange, e]

theorem sw_fixed {p a b : Cell} (B : Board) (pa : p ≠ a) (pb : p ≠ b) :
    swap a b B p = B p := by simp [swap,exchange,pa,pb]

def Invertible (B : Board) : Prop :=
  ∃ D : Board, (∀ p, D (B p) = p) ∧ (∀ p, B (D p) = p)

theorem retains_inverse (r : Run n B C s t k) (h : Invertible B) : Invertible C := by
  induction r with
  | stop _ => exact h
  | @step A C p q _z _d _ _ _ _ ih =>
    obtain ⟨D,inv,back⟩ := h
    apply ih
    refine ⟨fun x => exchange p q (D x),?_,?_⟩
    · intro x
      simp only [swap,inv,exchange_twice]
    · intro x
      simp only [swap,exchange_twice,back]

theorem relabel (r : Run n B C s t k) (g : Board) :
    Run n (fun p => g (B p)) (fun p => g (C p)) s t k := by
  induction r with
  | stop h => exact .stop h
  | step hs ht adj _ ih => exact .step hs ht adj ih

-- 覆盖标签的方向与输出盘坐标相反。反向运行不需要事先知道输入盘上的标签。
theorem inverse_run (r : Run n id C s t k) (A : Board) :
    ∃ D, Run n A D t s k ∧ ∀ p q, C q = p → D p = A q := by
  obtain ⟨E,left,_⟩ := retains_inverse r ⟨id,fun _ => rfl,fun _ => rfl⟩
  refine ⟨fun p => A (E p), ?_, ?_⟩
  · have hr := relabel r.reverse (fun p => A (E p))
    simpa only [left,id_eq] using hr
  · intro p q eq
    simp only [← eq,left]

def Clean (safe : Cell → Prop) (A B : Board) : Prop :=
  ∀ p, safe p → B p = A p

def Aux (n : Nat) (safe : Cell → Prop) (a b : Cell) (S : Nat) : Prop :=
  ∃ o h w u v, fits n o h w ∧ h+w ≤ S ∧
    within o h w a ∧ within o h w b ∧ within o h w u ∧ within o h w v ∧
    ¬safe u ∧ ¬safe v ∧ u ≠ v

def Aux3 (n : Nat) (safe : Cell → Prop) (s a b : Cell) (S : Nat) : Prop :=
  ∃ o h w u v, fits n o h w ∧ h+w ≤ S ∧
    within o h w s ∧ within o h w a ∧ within o h w b ∧
    within o h w u ∧ within o h w v ∧ ¬safe u ∧ ¬safe v ∧ u ≠ v

variable {safe : Cell → Prop} {A : Board} {K S : Nat}

theorem clean_swap (B : Board) (hu : ¬safe a) (hv : ¬safe b) :
    Clean safe B (swap a b B) :=
  fun _ h => sw_fixed B (fun e => hu (e ▸ h)) (fun e => hv (e ▸ h))

theorem safe_aux (x : safe a) (u : ¬safe b) : a ≠ b := fun h => u (h ▸ x)

theorem local_jump (jets : BlankJump K) (sa : safe a) (sb : safe b) (ab : a ≠ b)
    (h : Aux n safe a b S) (B : Board) :
    ∃ C, Run n B C a b (K*S) ∧ Clean safe (swap a b B) C := by
  obtain ⟨o,r,c,u,v,fit,small,ha,hb,hu,hv,nu,nv,diff⟩ := h
  have run := jets B fit ha hb hu hv ab (safe_aux sa nu) (safe_aux sa nv)
    (safe_aux sb nu) (safe_aux sb nv) diff
  refine ⟨_,run.weaken (Nat.mul_le_mul_left K small),?_⟩
  unfold jump
  split
  · exact clean_swap _ nu nv
  · exact fun _ _ => rfl

theorem local_pair (pair : DoubleSwap K) (ss : safe s) (_sa : safe a) (_sb : safe b)
    (spa : s ≠ a) (spb : s ≠ b) (ab : a ≠ b)
    (h : Aux3 n safe s a b S) (B : Board) :
    ∃ C, Run n B C s s (K*S) ∧ Clean safe (swap a b B) C := by
  obtain ⟨o,r,c,u,v,fit,small,hs,ha,hb,hu,hv,nu,nv,diff⟩ := h
  have run := pair B fit hs ha hb hu hv spa spb (safe_aux ss nu) (safe_aux ss nv) ab diff
  exact ⟨_,run.weaken (Nat.mul_le_mul_left K small),clean_swap _ nu nv⟩

end SlideNet

