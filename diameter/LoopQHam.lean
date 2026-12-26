-- SPDX-License-Identifier: MIT
-- 与按点表进行列表过滤的物理 Hamming 计数对齐。
import LoopQGDist
import LoopQDef
import LoopThreeCount
namespace LoopLock.Quant.Guard
open ThreeWay (ham)
set_option maxHeartbeats 900000
variable {q : Nat}

theorem filter_map_len {α β : Type} (f : α → β) (p : β → Bool) (l : List α) :
    ((l.map f).filter p).length=(l.filter (fun i => p (f i))).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.filter_cons,List.filter_cons]
    cases e : p (f a) <;> simp [e,ih]

def next (x : Word (q+1)) (i : Fin q) := x i.succ

theorem get_next (x : Word (q+1)) (j : Nat) (h : j<q) :
    get x (1+j)=get (next x) j := by
  rw [get,dif_pos (by omega),get,dif_pos h]
  exact congrArg x (Fin.ext (by simp; omega))

theorem hamming_eq (x y : Word q) : hamming x y=ham (ids q) x y := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let p := fun j => get x j != get y j
    let i : Fin (q+1) := ⟨0,by omega⟩
    have tail : count (fun j => p (1+j)) q=hamming (next x) (next y) := by
      apply count_congr
      intro j h
      simp only [p,get_next _ _ h,next]
    change count p (q+1)=_
    rw [show count p (q+1)=count p (1+q) by rw [Nat.add_comm q 1],count_cut,tail,ih]
    rw [ham,ham,ids,List.filter_cons]
    have f := filter_map_len (@Fin.succ q) (fun j => decide (x j≠y j)) (ids q)
    have c : count p 1=(if x i=y i then 0 else 1) := by
      change 0+(if get x 0 != get y 0 then 1 else 0)=(if x i=y i then 0 else 1)
      have a : get x 0=x i := by rw [get,dif_pos (by omega)]
      have b : get y 0=y i := by rw [get,dif_pos (by omega)]
      rw [a,b]; cases x i <;> cases y i <;> rfl
    rw [c]
    by_cases e : x i=y i
    · rw [if_pos e,if_neg (by exact fun t => (of_decide_eq_true t) e),f,Nat.zero_add]
      rfl
    rw [if_neg e,if_pos (decide_eq_true e),List.length_cons,f,Nat.add_comm]
    rfl

theorem ham_pos {x y : Word q} (ne : x≠y) : 1≤ham (ids q) x y := by
  apply Nat.le_of_not_gt
  intro h
  have e : ((ids q).filter (fun i => decide (x i≠y i))).length=0 := by
    unfold ham at h
    omega
  have emp := List.eq_nil_of_length_eq_zero e
  apply ne
  funext i
  by_cases t : x i=y i
  · exact t
  have m : i ∈ (ids q).filter (fun i => decide (x i≠y i)) :=
    List.mem_filter.mpr ⟨ids_all i,decide_eq_true t⟩
  rw [emp] at m
  contradiction

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.hamming_eq
#print axioms LoopLock.Quant.Guard.ham_pos

