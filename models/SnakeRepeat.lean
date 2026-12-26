-- SPDX-License-Identifier: MIT
-- 重复二元公式簇，同时控制极小超额和曼哈顿和的整除性。
import SnakeDP
namespace MDFlow.Input.Pair
open ClearRows Parking OptimalSearch Belt.Reversed MDPad MDStair
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
variable {f g : Raw} (u : Three f) (v : Three g) {d : Nat}

def alternate (f g : Raw) (d : Nat) (i : Fin (2*d)) : Raw :=
  if i.val%2=0 then f else both f g

def copies (d : Nat) (pos : 0<d) : Batch (2*d) where
  forms := alternate f g d
  cap := f.length+g.length+1
  pos := by omega
  three i := by
    unfold alternate
    split
    · exact u
    exact both_three u v
  bounded i := by
    unfold alternate
    split
    · omega
    rw [both_len]
    omega

def value (d : Nat) {T : Type} (a : Fin d → T) (w : T → Nat) :=
  total ((Belt.indices d).map (fun i => w (a i)))

theorem val_cons {T : Type} (n : Nat) (a : Fin (n+1) → T) (w : T → Nat) :
    value (n+1) a w=w (a ⟨0,Nat.succ_pos _⟩)+value n (fun i => a i.succ) w := by
  simp only [value,Belt.indices,List.map_cons,List.map_map,total,Function.comp_def]

theorem multiple (f g : Raw) (d : Nat) (w : Raw → Nat) :
    value (2*d) (alternate f g d) w=d*(w f+w (both f g)) := by
  induction d with
  | zero => rw [Nat.zero_mul]; rfl
  | succ d ih =>
    have e : (fun i : Fin (2*d) => alternate f g (d+1) i.succ.succ)=alternate f g d := by
      funext i
      unfold alternate
      have p : i.succ.succ.val%2=i.val%2 := by simp; omega
      rw [p]
    change value (2*d+1+1) _ _=_
    rw [val_cons,val_cons,e,ih]
    conv => rhs; rw [Nat.succ_mul]
    change w f+(w (both f g)+d*_) = _
    omega

noncomputable def unitError (f : Raw) := if lost f then 1 else 0

theorem failures (p : 0<d) :
    (copies u v d p).errors=d*(unitError f+unitError (both f g)) :=
  multiple f g d unitError

theorem charge (p : 0<d) :
    mass (copies u v d p).group=d*(Sharp.budget f+Sharp.budget (both f g)) :=
  multiple f g d Sharp.budget

theorem difference (p : 0<d) : (copies u v d p).errors=d ↔ Sat f ∧ ¬Sat g := by
  rw [failures]
  have q : unitError f+unitError (both f g)=(duo u v).errors :=
    (count 0 f g u v).symm
  rw [q,←error_iff u v]
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_left p (e.trans (Nat.mul_one d).symm),
    fun e => by rw [e,Nat.mul_one]⟩

theorem blank_even {n s : Nat} {A B : Normal n} (q : Walk (RealEdge n) A s B) :
    ∃ d : Int, (s:Int)+A.2.1+A.2.2=B.2.1+B.2.2+2*d := by
  induction q with
  | root => exact ⟨0,by omega⟩
  | snoc w e ih =>
    obtain ⟨d,h⟩ := ih
    have m := e.2.2.1
    unfold Adj at m
    rcases m with ⟨p,q|q⟩|⟨p,q|q⟩
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩

theorem even (f : Raw) : 2*(Sharp.budget f/2)=Sharp.budget f := by
  obtain ⟨d,h⟩ := blank_even (Sharp.upper f)
  rw [Sharp.corner_blank] at h
  simp only [rowGoal] at h
  omega

def half (u : Three f) (v : Three g) (d : Nat) (p : 0<d) :=
  4*(copies u v d p).step+Sharp.budget f/2+Sharp.budget (both f g)/2

theorem large (p : 0<d) : d≤half u v d p := by
  unfold half Batch.step
  omega

theorem base_even (p : 0<d) :
    (copies u v d p).M=2*d*half u v d p := by
  let B := copies u v d p
  have q : B.M=4*(2*d*B.step)+mass B.group := B.result.score
  change B.M=_
  rw [q,charge u v p]
  have h : Sharp.budget f+Sharp.budget (both f g)=
      2*(Sharp.budget f/2+Sharp.budget (both f g)/2) := by
    have a := even f; have b := even (both f g); omega
  rw [h]
  unfold half
  rw [Nat.add_assoc (4*_)]
  rw [Nat.mul_add (2*d),← Nat.mul_assoc d 2,Nat.mul_comm d 2]
  rw [Nat.mul_comm (2*d) (4*_),Nat.mul_assoc 4,Nat.mul_comm _ (2*d)]

#print axioms difference
#print axioms base_even
end MDFlow.Input.Pair


