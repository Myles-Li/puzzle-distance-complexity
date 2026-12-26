-- SPDX-License-Identifier: MIT
import Tiny24

/-!
先给每张盘找一条曼哈顿和逐步下降的合法前缀。
每次只核对发生移动的那一张数字牌的贡献，其余项由证书保证不变。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 900000

def taxi (i p : Nat) : Nat :=
  i/5-p/5 + (p/5-i/5) + (i%5-p%5) + (p%5-i%5)

theorem taxi_eq (i p : Nat) : taxi i p=md (xy i) (xy p) := by
  simp only [taxi,md,xy]; omega

def down (c d i : Nat) : Bool :=
  check c d i && decide (taxi i (d%32)=taxi i (c%32)+1)

theorem down_sound {c d i : Nat} (h : down c d i=true) :
    score 5 (board c)=score 5 (board d)+1 := by
  simp only [down,Bool.and_eq_true,check,decide_eq_true_eq] at h
  obtain ⟨⟨⟨cap,lo,hi,old,new⟩,_⟩,fall⟩ := h
  let t : Number 5 := ⟨i,cap⟩
  have rest (j : Number 5) (ne : j≠t) :
      weight (rowGoal 5) (board c) j=weight (rowGoal 5) (board d) j := by
    have e : (board c).1 j=(board d).1 j :=
      congrArg xy (digit_rest lo hi (show j.val≠i from fun e => ne (Fin.ext e)))
    unfold weight; rw [e]
  have balance := Belt.transfer (weight (rowGoal 5) (board c)) (weight (rowGoal 5) (board d)) (labels 5) (clean_labels 5) t (complete_labels 5 t) rest
  have shift : weight (rowGoal 5) (board c) t=weight (rowGoal 5) (board d) t+1 := by
    change md (xy i) (xy (digit (c/32) i))=md (xy i) (xy (digit (d/32) i))+1
    rw [old,new,← taxi_eq,← taxi_eq]
    exact fall
  unfold score manhattan
  omega

def Reached (c g : Nat) :=
  Belt.Solid 5 (board c) ∧ Strict (RealEdge 5) (score 5) 1 65 S g (board c) ∧
    g+score 5 (board c)=63

theorem initial : Reached start 0 := by
  refine ⟨play.1,.root ?_,?_⟩
  · rw [cost]; decide
  · exact (Nat.zero_add _).trans cost

theorem descend {c d i g : Nat} (prev : Reached c g) (h : down c d i=true) :
    Reached d (g+1) := by
  have slope := down_sound h
  obtain ⟨full,walk,rate⟩ := prev
  obtain ⟨e,next⟩ := check_sound full (Bool.and_eq_true _ _ |>.mp h).1
  refine ⟨next,.snoc walk e ?_,?_⟩
  · simp only [Nat.one_mul]; omega
  · omega

theorem many_strict {N : Nat} (pos : 0<N) (f : Fin N → Nat)
    (inj : ∀ i j, f i=f j → i=j)
    (paths : ∀ i, f i<32^25 ∧ ∃ g, Reached (f i) g) :
    Forced 5 N 1 65 S (score 5) := by
  have diff : S≠rowGoal 5 := fun e =>
    Nat.not_succ_le_zero _ (optimal.2 0 (by rw [e]; exact .root))
  apply force_strict pos (by decide) diff optimal _ _ (fun i => board (f i))
  · intro i j e
    exact inj _ _ (board_inj (paths i).1 (paths j).1 e)
  · intro i
    obtain ⟨g,_,p,_⟩ := (paths i).2
    exact ⟨g,p⟩
  · intro v k w; simpa using score_le w
  · exact fun v _ e => score_positive v e


end Geo.Tiny
