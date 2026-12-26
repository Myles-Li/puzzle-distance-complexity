-- SPDX-License-Identifier: MIT
-- 算法先从给定真值表构造点序，再逐步输出列平移与行平移。
-- 传入任意满足证书即可打印 k 步。有无证书均能打印 k+2 步。
import TableReach
import LoopQMRoute
import LoopQMSize

namespace LoopLock.Quant
open Tables Choice Family.Net
variable {cs : SAT.Raw} {q : Nat} {A B : Board}


def send (cs : SAT.Raw) (x : Fin q → Bool) (pi : List Int) : Word :=
  undo ((net cs q).wideEmit x pi)

def Wins (n k : Int) (A : Board) (w : Word) :=
  Legal n w ∧ Reaches n A w ∧ (w.length : Int)=k

theorem emit_count (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A)
    {pi : List Int} (ord : Order (net cs q).vs pi) :
    Wins (sideN cs q)
      (budgetK cs q+2*(pieces ((net cs q).edges x) pi:Int)-2) A (send cs x pi) := by
  have s := sound q h
  have u := base_bound cs q
  have d := ends_apart cs q
  obtain ⟨b,c,e⟩ := wideSlide s u d x ord
  refine ⟨b,(run_iff (wideValid s u d x) a _).mpr c,?_⟩
  unfold send budgetK
  omega

theorem guaranteed (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A) :
    Wins (sideN cs q) (budgetK cs q+2) A (send cs x (backupOrder cs x)) := by
  have e := emit_count h a (backup cs x).1
  rw [(backup cs x).2,show budgetK cs q+2*(↑(2:Nat):Int)-2=budgetK cs q+2 by omega] at e
  exact e

theorem traced (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A)
    {pi : List Int} (ord : Order (net cs q).vs pi) (p : path ((net cs q).edges x) pi) :
    Wins (sideN cs q) (budgetK cs q) A (send cs x pi) := by
  have e := emit_count h a ord
  rw [(pieces_one _ _).mpr p,show budgetK cs q+2*(↑(1:Nat):Int)-2=budgetK cs q by omega] at e
  exact e

theorem witness_route (h : SAT.Three cs) {x : Fin q → Bool} (a : Shows cs x A)
    (v : Int → Bool) (agr : ∀ i : Fin q, v i.val=x i) (truth : Valid cs v) :
    Wins (sideN cs q) (budgetK cs q) A (send cs x (hamiltonOrder cs x v)) := by
  have e := hamiltonOrder_ok cs x v agr truth
  exact traced h a e.1 e.2

namespace Middle
variable {d : Nat}

def quick (cs : SAT.Raw) (y : Guard.Word (dim q d)) :=
  send (wrap cs q d) y (plainOrder cs y)

theorem bypass (h : SAT.Three cs) (hd : 1≤d) {y : Guard.Word (dim q d)}
    (a : Shows (wrap cs q d) y A) (m : ¬Matches y) :
    Wins (size cs q d) (cap cs q d) A (quick cs y) := by
  have e := plainOrder_ok cs hd y m
  exact traced (three h q d) a e.1 e.2

theorem printed_end (h : SAT.Three cs) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    Wins (size cs q d) (cap cs q d) (view cs q d b)
      (quick cs (fun _ : Fin (dim q d) => b)) := by
  have e := endpointOrder_ok cs hq hd b
  have w := three h q d
  exact traced w (completed w (fun _ => b)) e.1 e.2

end Middle
#print axioms send
#print axioms guaranteed
#print axioms witness_route
#print axioms Middle.bypass
#print axioms Middle.printed_end
end LoopLock.Quant

