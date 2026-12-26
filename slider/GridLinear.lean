-- SPDX-License-Identifier: MIT
import GridCanvas

/-!
给定已经制好的有限路径表，在可原位更新的字 RAM 上按面积线性印盘。
本节计算数组槽的分配、读写、固定宽度记录的访问与坐标运算。
这里的界针对算法步骤，不是 Lean 运行时、内存回收或复制优化的耗时保证。
-/
namespace Grid
open TileCharge Physical PuzzleLogic SwitchCost Upper.Effort
variable {n m r : Nat}

namespace StaticPrint

def Canvas.view (β : Pos n) (a : Canvas n) : Board n := fun x =>
  let p := turn x
  turn (Upper.index β ((a.get p).getD (emb p)))

theorem Canvas.view_eq (β : Pos n) (ms : List Mark) :
    (sketch β ms).out.view β = transform (board β ms) := by
  funext x
  simp only [view,(sketch_eq β (turn x) ms).1]
  rfl

def transcribe (β : Pos n) (l r : Canvas n) :
    List (Pos n) → Meter (List (Pos n × Pos n × Pos n))
  | [] => ⟨[],1⟩
  | p::ps =>
    let t := transcribe β l r ps
    ⟨(p,l.view β p,r.view β p)::t.out,t.cost+50⟩

theorem transcribe_eq (β : Pos n) (l r : Canvas n) (ps : List (Pos n)) :
    (transcribe β l r ps).out = Offer.format (l.view β) (r.view β) ps ∧
    (transcribe β l r ps).cost = 50*ps.length+1 := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    simp only [transcribe,ih.1,ih.2,List.length_cons]
    exact ⟨rfl,by omega⟩

def Batch.fast (t : Batch) : Meter Offer :=
  let a := engrave false t.plates
  let b := engrave true t.plates
  let l := Canvas.sketch t.origin a.out
  let r := Canvas.sketch t.origin b.out
  let ps := enumerate t.n
  let q := transcribe t.origin l.out r.out ps.out
  ⟨⟨t.n,turn t.origin,6*a.out.length+t.offset,q.out⟩,
    a.cost+b.cost+l.cost+r.cost+ps.cost+q.cost+a.out.length+10⟩

theorem Batch.fast_eq (t : Batch) : t.fast.out = t.print.out := by
  simp only [Batch.fast,Batch.print,(transcribe_eq _ _ _ _).1,
    (rows_eq _ _ _ _).1,Canvas.view_eq]

def linearBudget (n : Nat) := 121*(n*n)+6*n+17

theorem Batch.fast_bound (t : Batch) (small : t.plates.length ≤ content t.plates)
    (bound : 4*content t.plates ≤ t.n*t.n) : t.fast.cost ≤ linearBudget t.n := by
  obtain ⟨la,ca⟩ := t.price_limit small bound false
  obtain ⟨lb,cb⟩ := t.price_limit small bound true
  have pos := enumerate_eq t.n
  simp only [Batch.fast,(Canvas.sketch_eq _ t.origin _).2,(transcribe_eq _ _ _ _).2,
    pos.1,positions,linearBudget]
  omega

#print axioms Canvas.view_eq
#print axioms transcribe_eq
#print axioms Batch.fast_eq
#print axioms Batch.fast_bound

end StaticPrint

open StaticPrint

theorem rapid (f : Statement m (Fin r)) :
    let t := compilation f
    t.n ≤ degreeFive m r f.size ∧ t.fast.out = issue f ∧ t.fast.cost ≤ linearBudget t.n := by
  obtain ⟨size,length,bound,read,_⟩ := bill f
  exact ⟨size,(Batch.fast_eq _).trans read,Batch.fast_bound _ length bound⟩

theorem rapid_direction (f : Statement m (Fin r)) :
    let t := guidance f
    t.n ≤ extent (m+1) r (f.size+12) ∧ t.fast.out = advice f ∧ t.fast.cost ≤ linearBudget t.n := by
  obtain ⟨size,length,bound,read,_⟩ := bill_direction f
  exact ⟨size,(Batch.fast_eq _).trans read,Batch.fast_bound _ length bound⟩

#print axioms rapid
#print axioms rapid_direction
end Grid
