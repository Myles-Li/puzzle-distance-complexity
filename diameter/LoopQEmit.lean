-- SPDX-License-Identifier: MIT
-- 一条已知点序直接代入物理单位步程序。可执行数据与可行性、精确字长两类命题分开定义。
import LoopQBill
import LoopQMRoute
namespace LoopLock.Quant.Program
open Family.Net
open SAT (Raw Three)
open ThreeWay (ham)
set_option maxHeartbeats 900000
variable {q d : Nat} {cs : Raw}

def emit (cs : Raw) (x : Fin q → Bool) (pi : List Int) : Word :=
  undo ((net cs q).wideEmit x pi)

def LegalLength (cs : Raw) (x : Fin q → Bool) (w : Word) (extra : Int) :=
  let g := net cs q
  Legal g.wideSide w ∧ Solves g.wideSide (g.wideBoard x) w ∧ (w.length : Int)=g.K+extra

theorem compile (h : Three cs) (x : Fin q → Bool) {pi : List Int} (o : Order (net cs q).vs pi)
    (p : path ((net cs q).edges x) pi) : LegalLength cs x (emit cs x pi) 0 := by
  obtain ⟨a,b,t⟩ := wideSlide (G:=net cs q) (sound q h) (base_bound cs q)
    (ends_apart cs q) x o
  rw [(pieces_one _ _).mpr p] at t
  refine ⟨a,b,?_⟩
  unfold emit
  omega

def via (cs : Raw) (x : Fin q → Bool) (v : Int → Bool) := emit cs x (hamiltonOrder cs x v)
def backup (cs : Raw) (x : Fin q → Bool) := emit cs x (backupOrder cs x)

theorem via_ok (h : Three cs) (x : Fin q → Bool) (v : Int → Bool)
    (agree : ∀ i : Fin q, v i.val=x i) (sat : Valid cs v) :
    LegalLength cs x (via cs x v) 0 := by
  have e := hamiltonOrder_ok cs x v agree sat
  exact compile h x e.1 e.2

theorem backup_ok (h : Three cs) (x : Fin q → Bool) :
    LegalLength cs x (backup cs x) 2 := by
  have e := Quant.backup cs x
  obtain ⟨a,b,t⟩ := wideSlide (G:=net cs q) (sound q h) (base_bound cs q)
    (ends_apart cs q) x e.1
  rw [e.2] at t
  refine ⟨a,b,?_⟩
  unfold backup emit
  omega

def automatic (cs : Raw) (y : Guard.Word (Middle.dim q d)) :=
  via (Middle.wrap cs q d) y (Middle.freeWitness cs y)

theorem automatic_ok (h : Three cs) (hd : 1≤d) {y : Guard.Word (Middle.dim q d)}
    (a : ¬Middle.Matches y) :
    LegalLength (Middle.wrap cs q d) y (automatic cs y) 0 := by
  have u := Middle.automatic cs hd y a
  exact via_ok (Middle.three h q d) _ _ u.1 u.2

theorem away_ok (h : Three cs) (hd : 1≤d) {y : Guard.Word (Middle.dim q d)}
    (b : Bool) (far : ham (ids (Middle.dim q d)) y (fun _ => b)≠d*q) :
    LegalLength (Middle.wrap cs q d) y (automatic cs y) 0 := by
  have u := Middle.easy_away cs hd y b far
  exact via_ok (Middle.three h q d) _ _ u.1 u.2

theorem end_ok (h : Three cs) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    let y : Guard.Word (Middle.dim q d) := fun _ => b
    LegalLength (Middle.wrap cs q d) y (automatic cs y) 0 := by
  have t := Middle.endpointOrder_ok cs hq hd b
  exact compile (Middle.three h q d) _ t.1 t.2

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.emit
#print axioms LoopLock.Quant.Program.via
#print axioms LoopLock.Quant.Program.backup
#print axioms LoopLock.Quant.Program.automatic
#print axioms LoopLock.Quant.Program.via_ok
#print axioms LoopLock.Quant.Program.backup_ok
#print axioms LoopLock.Quant.Program.automatic_ok
#print axioms LoopLock.Quant.Program.away_ok
#print axioms LoopLock.Quant.Program.end_ok

