-- SPDX-License-Identifier: MIT
import EditLoopBits
import EditFour

/-!
双表按盘内标签定义，直接使用 Loopover 制造器的实际解长。
成立条件仅为原子句长度至多三、中心码重复数为正。
-/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
open LoopLock.Quant (ids)
open LoopLock.Quant.Middle (dim pack wrap)
open LoopLock.ThreeWay (ham)
variable {q d : Nat} {cs : LoopLock.SAT.Raw}

open LoopLock.Quant (Shows Accept Completion table sideN budgetK completed short_iff available)
open LoopLock.Quant.Middle (three accepts)


def loopGraph (cs : LoopLock.SAT.Raw) (q d : Nat) : Graph LoopLock.Board :=
  let f := wrap cs q d
  let m := LoopLock.Quant.Middle.dim q d
  ⟨fun A => Completion f m A ∧ LoopLock.Tables.Within (sideN f m) A (budgetK f m),
   fun A C t => LoopLock.ThreeWay.differences (sideN f m) A C=t⟩

def loopFace (cs : LoopLock.SAT.Raw) (u : Code q d) : LoopLock.Board :=
  LoopLock.Quant.table (wrap cs q d) (LoopLock.Quant.Middle.dim q d) (shift u)

theorem loop_test (h : LoopLock.SAT.Three cs) (hd : 1≤d)
    {u : Code q d} {A} (a : Shows (wrap cs q d) (shift u) A) :
    (loopGraph cs q d).ok A ↔ (Matched hd u → Accept cs (read hd u)) := by
  have ok := LoopLock.Quant.found (three h q d) a
  change Completion _ _ _ ∧ _ ↔ _
  rw [and_iff_right ok,short_iff (three h q d) a,accepts cs hd,shifted (hd:=hd)]
  have decode (m : Matched hd u) :
      LoopLock.Quant.Middle.read (shift u)=read hd u := by
    have e := (congrArg shift m).trans (center_shift _ _)
    rw [e,LoopLock.Quant.Middle.read_pack hd]
  exact ⟨fun e m => decode m ▸ e m,fun e m => (decode m).symm ▸ e m⟩

def loopChart (q : Nat) (hd : 1≤d) (h : LoopLock.SAT.Three cs) :
    Chart (loopGraph cs q d) q hd where
  shows u A := Shows (wrap cs q d) (shift u) A
  exists_at u := ⟨loopFace cs u,completed (three h q d) (shift u)⟩
  covers A a := by
    obtain ⟨w,p⟩ := (available _ (three h q d)).mp a.1
    obtain ⟨u,rfl⟩ := reindex_onto (dimensions q d) w
    exact ⟨u,p⟩
  metric := by
    intro u v A C a c t
    have e := LoopLock.Quant.isometry (three h q d) a c
    change LoopLock.ThreeWay.differences _ A C=t ↔ _
    rw [e,shift,shift,reindex_ham]
    exact eq_comm
  free a out := (loop_test h hd a).mpr (fun m => (out m).elim)

theorem loop_show {hd : 1≤d} (h : LoopLock.SAT.Three cs) (u : Code q d) :
    (loopChart q hd h).shows u (loopFace cs u) :=
  completed (three h q d) (shift u)

theorem loop_geometry (h : LoopLock.SAT.Three cs) (hd : 1≤d) (room : 3≤width q d) :
    let G := loopGraph cs q d
    Shortest G (loopFace cs (zeros (width q d))) (loopFace cs (ones (width q d))) (width q d) ∧
    ∀ X Y, G.ok X → G.ok Y → ∃ t k, G.differs X Y (3*t) ∧ Shortest G X Y k ∧
      k≤width q d ∧ (k=t ∨ (d=1 ∧ t=2 ∧ k=4 ∧ Stretch G X Y)) :=
  geometry (loopChart q hd h) room (loop_show h _) (loop_show h _)

#print axioms loop_test
#print axioms loopChart
#print axioms loop_geometry

end Grid.Duo.Middle.Edition
