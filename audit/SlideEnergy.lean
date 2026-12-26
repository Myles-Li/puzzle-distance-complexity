-- SPDX-License-Identifier: MIT
-- 含空格的逐牌曼哈顿和。一个真实滑步至多改变两单位。
import SlideFinish
import RectLayer
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

namespace SlideCore.Finishing
open Rect
variable {n k r d : Nat} {A B : Board} {x y a b : Cell}

def rawC (z : Grid n n) : Cell := (z.1.val,z.2.val)
def bounded (x : Cell) (hx : inside n x) : Grid n n := (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩)

theorem raw_iff (x y : Grid n n) : rawC x=rawC y ↔ x=y :=
  ⟨fun e => Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)),
   fun e => congrArg rawC e⟩

theorem raw_sw (s t z : Grid n n) :
    rawC (P.sw s t z) = exchange (rawC s) (rawC t) (rawC z) := by
  rw [P.sw_def]
  unfold exchange
  simp only [raw_iff]
  split <;> first | rfl | split <;> rfl

theorem triangle (a b c : Cell) : dist a c≤dist a b+dist b c := by
  unfold dist; omega

def H (A : Board) (z : Grid n n) := dist (rawC z) (A (rawC z))
def work (n : Nat) (A : Board) := Rect.mass (m:=n) (n:=n) (H A)

theorem work_step (A : Board) (hx : inside n x) (hy : inside n y)
    (edge : dist x y=1) : work n A≤work n (swap x y A)+2 := by
  let s := bounded x hx
  let t := bounded y hy
  let S := P.sw s t
  let B := swap x y A
  let f (z : Grid n n) := H B (S z)
  let g (z : Grid n n) := if z=s then 1 else 0
  let h (z : Grid n n) := if z=t then 1 else 0
  have bound (z : Grid n n) : H A z ≤ f z + g z + h z := by
    have step : dist (rawC z) (rawC (S z))≤g z+h z := by
      by_cases e : z=s
      · subst z
        rw [show S s=t from P.sw_left _ _]
        change dist x y≤_
        rw [edge]; simp [g]; omega
      by_cases r : z=t
      · subst z
        rw [show S t=s from P.sw_right _ _]
        change dist y x≤_
        rw [dist_symm,edge]; simp [h]
      rw [show S z=z from P.sw_other e r]
      simp [dist]
    have dest : B (rawC (S z))=A (rawC z) := by
      change A (exchange (rawC s) (rawC t) (rawC (P.sw s t z)))=_
      rw [raw_sw,exchange_twice]
    have tr := triangle (rawC z) (rawC (S z)) (B (rawC (S z)))
    rw [dest] at tr
    change dist _ _≤dist _ (B _)+_+_
    rw [dest]; omega
  have le : Rect.mass (m:=n) (n:=n) (H A) ≤ Rect.mass (fun z => f z+g z+h z) :=
    total_le (fun i => total_le (fun j => bound (i,j)))
  have add (u v : Grid n n → Nat) :
      Rect.mass (fun z => u z+v z)=Rect.mass u+Rect.mass v := by
    unfold Rect.mass; simp only [total_add]
  have mf : Rect.mass f=work n B := mass_reindex S (H B)
  have mg : Rect.mass g=1 := mass_pick s (fun _ => 1)
  have mh : Rect.mass h=1 := mass_pick t (fun _ => 1)
  rw [add,add,mf,mg,mh] at le
  exact le

theorem work_run (h : Run n A B a b k) : work n A≤work n B+2*k := by
  induction h with
  | stop => omega
  | @step A _ _ _ _ _ hx hy e _ ih =>
    have s := work_step A hx hy e
    omega

@[simp] theorem work_zero (n : Nat) : work n id=0 := by
  simp [work,Rect.mass,H,dist]

-- 不要求其余位置的位移非零，只取左上角 r×r 格的下界。
theorem head_total {f : Fin n → Nat} (hr : r≤n)
    (h : ∀ i : Fin n, i.val<r → d≤f i) : r*d≤total n f := by
  induction n with
  | zero => have e : r=0 := by omega
            rw [e,Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    by_cases e : r=n+1
    · subst r
      rw [← total_const]
      exact total_le (fun i => h i i.isLt)
    rw [total]
    have low := ih (f:=fun i => f i.castSucc) (by omega) (fun i hi => h _ hi)
    omega

theorem box_lower (hr : r≤n) (h : ∀ i j, i<r → j<r → d≤dist (i,j) (A (i,j))) :
    r*(r*d)≤work n A := by
  apply head_total hr
  intro i hi
  exact head_total hr (fun j hj => h i.val j.val hi hj)

end SlideCore.Finishing
#print axioms SlideCore.Finishing.work_run
#print axioms SlideCore.Finishing.box_lower
