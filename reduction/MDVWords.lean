-- SPDX-License-Identifier: MIT
import MDVUnit
import MDVScan
import MDRealIff
/-!
实际有限滑块盘上的编译和反编译。端口日志可按静态表确定读回，
严格解再次翻译后得到完全相同的空格步字。
-/
namespace MDCalls.RouteBook
open MDFlow MDScene MDVisit MDJoin Parking Belt.Reversed
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 2000
variable {T C X : Type} {w : Wire T C} {s : Split w X}
   {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
   (en : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)
   (z : Root L) [DecidableEq C] [DecidableEq X]
   {cs ds : Log (Units T C X)} {paid : Bool}

def word (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (paid : Bool) (cs : Log (Units T C X)) : Word :=
  surround (Tape.output (plans L guard mounts paid cs) cs)

def ticks (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (paid : Bool) (cs : Log (Units T C X)) :=
  (Tape.applyAll (plans L guard mounts paid cs) [] cs).time

def Good (D : Dock (Units T C X)) (guard : T) (paid : Bool) (cs : Log (Units T C X)) :=
  Trail (1,0) (edges cs) (0,1) ∧ Allowed D guard paid cs

theorem encode (root : Root L) (ok : Good (figure en r h) guard paid cs) :
    let ws := word L guard mounts paid cs
    let tags := shell (figure en r h).base
    Follows L.n (board L.n tags) ws (rowGoal L.n) ∧
    ws.length=amount tags+(if paid then 2 else 0) ∧
    Tape.readLog (figure en r h) ws=cs ∧
    ticks L guard mounts paid cs≤Tape.cost cs.length ws.length := by
  dsimp only
  let P := plans L guard mounts paid cs
  have go := checked en r h ok.2
  have start := figure_first en r h root
  obtain ⟨trail,⟨v,play,settled⟩,size,safe,rate⟩ := Tape.render ok.1 start go
  have avoid : Avoid (Tape.output P cs) := by
    intro a b hit
    obtain ⟨i,inSide,outSide⟩ := safe a b hit
    exact figure_safe en r h root i inSide outSide
  have off := figure_shield en r h root
  obtain ⟨path,all,done,steps⟩ := shell_intro off.clear start (figure_last en r h root)
    trail play settled avoid
  refine ⟨(figure_board en r h root).forward_word path all done,?_,?_,?_⟩
  · rw [word,steps,size,shell_amount]
    omega
  · have joined := (Tape.play P ok.1 (D:=figure en r h) (fun i => (go i).1)).1
    exact Tape.readLog_ok joined
  rw [word,steps]
  unfold Tape.cost at *
  unfold ticks
  omega

theorem injective (root : Root L) {more : Bool}
    (left : Good (figure en r h) guard paid cs)
    (right : Good (figure en r h) guard more ds)
    (eq : word L guard mounts paid cs=word L guard mounts more ds) : cs=ds :=
  (encode en r h root left).2.2.1.symm.trans
    ((congrArg (Tape.readLog (figure en r h)) eq).trans (encode en r h root right).2.2.1)


theorem start_clear (root : Root L) : (figure en r h).exterior (1,0) := by
  intro i m
  apply figure_first en r h root
  exact (figure_src en r h _).mpr ⟨i,(depot_src h _ _).mp (mem_cat.mpr (.inl m))⟩

theorem finish_clear (root : Root L) : (figure en r h).exterior (0,1) := by
  intro i m
  apply figure_last en r h root
  exact (figure_dst en r h _).mpr ⟨i,(depot_dst h _ _).mp (mem_cat.mpr (.inl m))⟩

theorem decode (root : Root L) {ws : Word}
    (real : Follows L.n (board L.n (shell (figure en r h).base)) ws (rowGoal L.n))
    (eq : ws.length=amount (shell (figure en r h).base)) :
    let l := Tape.readLog (figure en r h) ws
    Good (figure en r h) guard false l ∧ word L guard mounts false l=ws ∧
    ∀ i a b, (i,a,b)∈l → a∈((figure en r h).part i).ins ∧ b∈((figure en r h).part i).outs := by
  dsimp only
  obtain ⟨trail,t,run,done⟩ := (figure_board en r h root).reverse_word real eq
  obtain ⟨w,v,path,play,final,same⟩ := shell_exact (figure_shield en r h root)
    (figure_first en r h root) trail run done
  obtain ⟨l,info,ports,legal,reprint⟩ := Tape.peel (compiled en r h) path play final
    (start_clear en r h root) (finish_clear en r h root)
  have good : Good (figure en r h) guard false l := by
    refine ⟨info,fun i => ?_⟩
    simpa only [Bool.false_eq_true,false_and,if_false] using legal i
  have printed : word L guard mounts false l=ws := by
    rw [same,reprint]; rfl
  have key := (encode en r h root good).2.2.1
  rw [printed] at key
  rw [key]; exact ⟨good,printed,ports⟩

#print axioms encode
#print axioms injective
#print axioms decode

end MDCalls.RouteBook
