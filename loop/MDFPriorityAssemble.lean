-- SPDX-License-Identifier: MIT
-- 先沿原网络取一次访问记录，再确定所有新增时序要求，输出模式表及新轨迹。
import MDFPriorityRewire
namespace MDBudget.Priority
open MDFlow MDFlow.Bip.Source
variable {I J T C : Type} [DecidableEq I] [DecidableEq J]

def modeRows (g : T → Bill Bool) (xs : List T) :=
  Bill.each (fun t => let b := g t; ⟨(t,b.val),b.time+1⟩) xs

theorem modeRows_ok {g : T → Bill Bool} {ρ : T → Bool} {k : Nat}
    (u : ∀ t,(g t).val=ρ t) (h : ∀ t,(g t).time≤k) (xs : List T) :
    (modeRows g xs).val=xs.map (fun t => (t,ρ t)) ∧
    (modeRows g xs).time≤(k+2)*xs.length+1 := by
  rw [modeRows,Bill.each_val]
  refine ⟨?_,Bill.each_time _ _ (k+1) (fun i _ => Nat.succ_le_succ (h i))⟩
  simp only [u]

def changeTrace (d : Source.Data T C) (ys : List (Port T C)) : Source.Data T C :=
  {d with trace:=ys}

theorem changed {d : Source.Data T C} {N : Net T C} (h : Source.Ready N [] d)
    (ys : List (Port T C)) : Source.Ready N ys (changeTrace d ys) :=
  ⟨h.t,h.c,h.g,h.e,h.w,rfl⟩

abbrev Result (I J : Type) :=
  Source.Data (Control I J) (MDFlow.Priority.Tests (Test I J)) × List (Control I J × Bool)

def assemble (d : Original I J) (x : Witness I) : Bill (Result I J) :=
  let a := replay d (seed x)
  let b := rewire d MDFlow.Triple.polarity
  let g := modes x a.val
  let c := replay b.val g
  let rows := modeRows g d.taps
  ⟨(changeTrace b.val c.val,rows.val),a.time+b.time+c.time+rows.time+1⟩

def assembleCost (v t c w z : Nat) :=
  replayCost w (v+2)+overhead w c+replayCost z (modeCost v w)+((modeCost v w+2)*t+1)+1

def assignment (F : MDFlow.Triple I J) (x : Option (I → Bool)) :=
  MDFlow.Priority.assigned F.schema (truth x)

def output (F : MDFlow.Triple I J) (x : Option (I → Bool)) :=
  MDFlow.Priority.word F.schema (assignment F x)

def network (F : MDFlow.Triple I J) := MDFlow.Priority.net F.schema

def Ok (F : MDFlow.Triple I J) (x : Option (I → Bool)) (r : Result I J) :=
  Source.Ready (network F) (output F x) r.1 ∧
  r.2=(network F).taps.seq.map (fun t => (t,assignment F x t))

theorem assembled (F : MDFlow.Triple I J) (x : Option (I → Bool))
    {d : Original I J} (u : Source.Ready F.net [] d) :
    Ok F x (assemble d (labels F x)).val ∧
    (assemble d (labels F x)).time≤assembleCost (n F) F.net.taps.seq.length
      F.net.clocks.seq.length (Source.width F.net) (Source.width (network F)) := by
  obtain ⟨a,b⟩ := first_pass F x u
  obtain ⟨p,q⟩ := rewired (S:=F.schema) u
  let g := modes (labels F x) (initial F x)
  have f (t : Control I J) : (g t).val=assignment F x t := (modes_ok F x t).1
  have h (t : Control I J) : (g t).time≤modeCost (n F) (Source.width F.net) :=
    (modes_ok F x t).2
  obtain ⟨r,s⟩ := replay_ok (g:=g) (ρ:=assignment F x) p f h
    (MDFlow.Priority.route F.schema _) (congrArg Nat.succ (MDFlow.Priority.length F.schema (truth x)))
  obtain ⟨j,k⟩ := modeRows_ok (g:=g) (ρ:=assignment F x) f h d.taps
  rw [u.t] at j k
  dsimp only [assemble]
  rw [a,u.t]
  refine ⟨⟨?_,j⟩,Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b q) s) k)⟩
  exact r.symm ▸ changed p (output F x)

#print axioms assembled
end MDBudget.Priority
