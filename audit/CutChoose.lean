-- SPDX-License-Identifier: MIT
-- 高位选择按帕斯卡递推编号，编号只在证明中使用，允许系数取负。
import CutRange
set_option maxHeartbeats 1200000
namespace LiteralLength
variable {r p t m s i j : Nat} {F : Field}

def choose : Nat → Nat → Nat
  | _,0 => 1
  | 0,_+1 => 0
  | p+1,t+1 => choose p (t+1)+choose p t

def select (r : Nat) : Nat → Nat → Nat → List Nat
  | _,0,_ => []
  | 0,_+1,_ => []
  | p+1,t+1,i =>
    if i<choose p (t+1) then select r p (t+1) i
    else (r+p)::select r p t (i-choose p (t+1))

def value (F : Field) (s : Nat) : List Nat → Int
  | [] => 0
  | i::w => read F s i+value F s w

def dist : List Nat → Prop
  | [] => True
  | i::w => i∉w ∧ dist w

def Group (r m t : Nat) (l : List Nat) :=
  l.length=t ∧ dist l ∧ ∀ i, i∈l → r≤i ∧ i<m

theorem group_nil (r p : Nat) : Group r p 0 [] :=
  ⟨rfl,trivial,by simp⟩

theorem unrank (r : Nat) (hi : i<choose p t) :
    Group r (r+p) t (select r p t i) := by
  induction p generalizing t i with
  | zero =>
    cases t with
    | zero => exact group_nil _ _
    | succ t => exact False.elim (Nat.not_lt_zero _ hi)
  | succ p ih =>
    cases t with
    | zero => exact group_nil _ _
    | succ t =>
      rw [select,←Nat.add_assoc]
      rw [choose] at hi
      split
      · rename_i h
        obtain ⟨a,b,q⟩ := ih h
        exact ⟨a,b,fun j hj => ⟨(q _ hj).1,Nat.lt_succ_of_lt (q _ hj).2⟩⟩
      obtain ⟨a,b,q⟩ := ih (by omega : i-choose p (t+1)<choose p t)
      refine ⟨by rw [List.length_cons,a],⟨?_,b⟩,?_⟩
      · intro u; have := q _ u;omega
      intro j hj
      rcases List.mem_cons.mp hj with eq|h
      · omega
      have := q _ h;omega

theorem inside (F : Field) (s r : Nat) (hi : i<choose p t) (x : Int)
    (h : Within F s r x) :
    Within F s (r+p) (value F s (select r p t i)+x) := by
  induction p generalizing t i with
  | zero =>
    cases t with
    | zero => rw [select,value,Int.zero_add];exact h
    | succ t => exact False.elim (Nat.not_lt_zero _ hi)
  | succ p ih =>
    cases t with
    | zero =>
      rw [select,value,Int.zero_add]
      exact h.grow (by omega)
    | succ t =>
      rw [select,←Nat.add_assoc]
      rw [choose] at hi
      split
      · rename_i b
        exact (ih b).stay
      rw [value,Int.add_assoc,Int.add_comm (read F s (r+p))]
      exact (ih (by omega : i-choose p (t+1)<choose p t)).add

end LiteralLength
#print axioms LiteralLength.unrank
#print axioms LiteralLength.inside
