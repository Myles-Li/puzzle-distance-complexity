-- SPDX-License-Identifier: MIT
-- 保存配对列的端点值。每次列向量切换只走一遍实际列，把已生成的垂直步存为累加器。
import LoopQEmit
namespace LoopLock.Quant.Program
open Family.Net Ternary
open SAT (Raw Three)
set_option maxHeartbeats 900000
variable {I : Type} {G : Family.Net I} {n : Int}

def frozenPair (s t : Slot) : Signal := fun v => bit v s-bit v t
def frozenAdd (G : Family.Net I) (x : I → Bool) : List I → List Signal
  | [] => []
  | i::is => frozenPair (G.headL x i) (G.headR x i) :: zeroVec :: frozenAdd G x is

def frozenCols (G : Family.Net I) (x : I → Bool) :=
  G.core.map lamp ++ frozenAdd G x G.ids

theorem frozen_ok (G : Family.Net I) (x : I → Bool) :
    frozenCols G x=G.signedCols x := by
  have e (l : List I) : frozenAdd G x l=G.signedAdd x l := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [frozenAdd,signedAdd,ih]; rfl
  rw [frozenCols,signedCols,e]

def readAt : Option Int → Signal → Int
  | none,_ => 0
  | some i,s => s i

theorem read_off (a : Option Int) : readAt a zeroVec=0 := by
  cases a <;> rfl

def shiftAll (a b : Option Int) : Nat → List Signal → Word → Word
  | _,[],w => w
  | j,s::l,w => shiftAll a b (j+1) l (Ternary.shift j (readAt a s) (readAt b s) ++ w)

theorem shiftAll_eq (a b : Option Int) (u v : Signal) (j : Nat) (l : List Signal)
    (first : ∀ i : Nat, i<l.length → u (↑(j+i))=readAt a (signalAt l i))
    (later : ∀ i : Nat, i<l.length → v (↑(j+i))=readAt b (signalAt l i)) :
    shiftAll a b j l (Ternary.walk u v j) = Ternary.walk u v (j+l.length) := by
  induction l generalizing j with
  | nil => rfl
  | cons s l ih =>
    have p : u j=readAt a s := first 0 (by simp)
    have t : v j=readAt b s := later 0 (by simp)
    rw [shiftAll,←p,←t,←Ternary.walk,List.length_cons,
        show j+l.length.succ=j+1+l.length by omega]
    apply ih
    · intro i h
      rw [show j+1+i=j+(i+1) by omega]
      exact first (i+1) (by simp; omega)
    intro i h
    rw [show j+1+i=j+(i+1) by omega]
    exact later (i+1) (by simp; omega)

theorem walk_tail (u v : Signal) {k r : Nat} (ge : k≤r)
    (z : ∀ i : Nat, k≤i → i<r → u i=v i) : Ternary.walk u v r=Ternary.walk u v k := by
  induction r with
  | zero => rw [show k=0 by omega]
  | succ r ih =>
    by_cases t : k=r+1
    · rw [t]
    have e := z r (by omega) (by omega)
    rw [Ternary.walk,Ternary.shift,if_pos e,List.nil_append]
    exact ih (by omega) (fun i b c => z i b (by omega))

def profile (n : Int) (l : List Signal) (a : Option Int) (c : Int) :=
  readAt a (signalAt l (c%n).toNat)

theorem profile_id (nn : 0≤n) (l : List Signal) (a : Option Int) (i : Nat) (m : i<n.toNat) :
    profile n l a i=readAt a (signalAt l i) := by
  have t : (i:Int)<n := by
    have z := Int.toNat_of_nonneg nn
    omega
  rw [profile,Int.emod_eq_of_lt (by omega) t]
  rfl

theorem vertical_eq (l : List Signal) (ge : (l.length : Int)≤n) (a b : Option Int) :
    shiftAll a b 0 l []=Ternary.walk (profile n l a) (profile n l b) n.toNat := by
  have nn : 0≤n := by omega
  have e := Int.toNat_of_nonneg nn
  have g : l.length≤n.toNat := by omega
  rw [walk_tail (k:=l.length) _ _ g ?_]
  · have t := shiftAll_eq a b (profile n l a) (profile n l b) 0 l
      (fun i h => by rw [Nat.zero_add,profile_id nn _ _ _ (by omega)])
      (fun i h => by rw [Nat.zero_add,profile_id nn _ _ _ (by omega)])
    rw [Nat.zero_add] at t
    exact t
  intro i lo hi
  rw [profile_id nn _ _ _ hi,profile_id nn _ _ _ hi,signalAt_off lo,read_off,read_off]

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.frozen_ok
#print axioms LoopLock.Quant.Program.vertical_eq

