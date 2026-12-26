-- SPDX-License-Identifier: MIT
import EditDistance
import UncertainMetric
import LoopQMHam

/-! 循环行列拼图与滑块共用实际编码顺序。两份汉明计数通过逐位归纳对齐。 -/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
open LoopLock.Quant (ids)
open LoopLock.Quant.Middle (wrap)
open LoopLock.ThreeWay (ham)
variable {m n : Nat}

theorem same_ham (x y : Bits m) : ham (ids m) x y=distance x y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let i : Fin (m+1) := ⟨0,by omega⟩
    have red := LoopLock.Quant.Guard.filter_map_len (@Fin.succ m)
      (fun j => decide (x j≠y j)) (ids m)
    have old := ih (fun j => x j.succ) (fun j => y j.succ)
    rw [ham] at old
    rw [ham,ids,List.filter_cons,distance,SwitchCost.count,total]
    change (if decide (x i≠y i) then
      i :: (List.map Fin.succ (ids m)).filter (fun j => decide (x j≠y j))
      else (List.map Fin.succ (ids m)).filter (fun j => decide (x j≠y j))).length=
      (x i != y i).toNat + distance (fun j => x j.succ) (fun j => y j.succ)
    split <;> simp only [List.length_cons,red,old] <;> rename_i h <;>
      cases a : x i <;> cases b : y i <;> simp [a,b,Nat.add_comm] at h ⊢

def reindex (e : m=n) (x : Bits m) : Bits n := fun i => x ⟨i.val,e ▸ i.isLt⟩

theorem reindex_ham (e : m=n) (x y : Bits m) :
    ham (ids n) (reindex e x) (reindex e y)=distance x y := by
  subst n
  exact same_ham x y

theorem reindex_onto (e : m=n) (x : Bits n) : ∃ u, reindex e u=x := by
  subst n
  exact ⟨x,rfl⟩

theorem reindex_inj (e : m=n) {x y : Bits m} (h : reindex e x=reindex e y) : x=y := by
  subst n
  exact h

variable {q d : Nat}

theorem dimensions (q d : Nat) : width q d=LoopLock.Quant.Middle.dim q d := by
  rw [width,LoopLock.Quant.Middle.dim,Nat.mul_comm q d]

def shift (u : Code q d) : Bits (LoopLock.Quant.Middle.dim q d) := reindex (dimensions q d) u

theorem center_shift (d : Nat) (x : Bits q) : shift (center d x)=LoopLock.Quant.Middle.pack d x := by
  funext i
  by_cases lo : i.val<q*d
  · have h : i.val<d*q := by rwa [Nat.mul_comm]
    simp only [shift,reindex,center,cat,dif_pos lo,copies,base,LoopLock.Quant.Middle.pack,
      LoopLock.Quant.Middle.expected,if_pos h,LoopLock.Quant.Guard.get,
      dif_pos (LoopLock.Quant.Middle.valid_mod i.isLt)]
  have h : ¬i.val<d*q := by rwa [Nat.mul_comm]
  simp only [shift,reindex,center,cat,dif_neg lo,anti,copies,base,LoopLock.Quant.Middle.pack,
    LoopLock.Quant.Middle.expected,if_neg h,LoopLock.Quant.Guard.get,
    dif_pos (LoopLock.Quant.Middle.valid_mod i.isLt)]
  apply congrArg Bool.not
  apply congrArg x
  apply Fin.ext
  have z := Nat.add_mul_mod_self_left (i.val-q*d) q d
  rw [show i.val-q*d+q*d=i.val by omega] at z
  exact z.symm

theorem shifted {hd : 1≤d} (u : Code q d) :
    LoopLock.Quant.Middle.Matches (shift u) ↔ Matched hd u := by
  rw [LoopLock.Quant.Middle.matches_iff hd]
  constructor
  · intro h
    have eq := reindex_inj (dimensions q d) (h.trans (center_shift _ _).symm)
    rw [eq]
    exact fits hd _
  intro h
  have eq := (congrArg shift h).trans (center_shift _ _)
  rw [eq,LoopLock.Quant.Middle.read_pack hd]

#print axioms same_ham
#print axioms center_shift
#print axioms shifted

end Grid.Duo.Middle.Edition
