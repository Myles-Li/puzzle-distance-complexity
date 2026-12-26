-- SPDX-License-Identifier: MIT
-- 坏赋值逐个原样嵌入；靠近任一端点的整个球都给出可计算的匹配见证。
import LoopQGEquiv
import LoopQGDist
namespace LoopLock.Quant.Guard
open Network Sparse
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q r : Nat}

theorem plug_accept (cs : Raw) (r : Nat) (x : Word q) :
    Accept (wrap cs q r) (plug r x) ↔ Accept cs x := by
  rw [accepts,read_plug]
  exact ⟨fun h => h (plug_active r x),fun h _ => h⟩

theorem bad_iff (cs : Raw) (y : Word (width q r)) :
    ¬Accept (wrap cs q r) y ↔ y=plug r (read y) ∧ ¬Accept cs (read y) := by
  rw [accepts,←active_plug]
  constructor
  · intro h
    by_cases a : Active y
    · exact ⟨a,fun t => h (fun _ => t)⟩
    exact (h (fun t => (a t).elim)).elim
  exact fun h t => h.2 (t h.1)

abbrev Bad (cs : Raw) (q : Nat) := {x : Word q // ¬Accept cs x}

def addTags (cs : Raw) (r : Nat) (x : Bad cs q) : Bad (wrap cs q r) (width q r) :=
  ⟨plug r x.val,fun h => x.property ((plug_accept cs r x.val).mp h)⟩

def dropTags (cs : Raw) (y : Bad (wrap cs q r) (width q r)) : Bad cs q :=
  ⟨read y.val,((bad_iff cs y.val).mp y.property).2⟩

theorem bad_bijection (cs : Raw) (q r : Nat) :
    (∀ x : Bad cs q, dropTags cs (addTags cs r x)=x) ∧
    (∀ y : Bad (wrap cs q r) (width q r), addTags cs r (dropTags cs y)=y) := by
  refine ⟨fun x => Subtype.eq (read_plug r x.val),fun y => ?_⟩
  exact Subtype.eq ((bad_iff cs y.val).mp y.property).1.symm

theorem bad_isometry (cs : Raw) (r : Nat) (x z : Bad cs q) :
    hamming (addTags cs r x).val (addTags cs r z).val=hamming x.val z.val :=
  isometry x.val z.val r

theorem forall_iff (cs : Raw) (q r : Nat) :
    (∀ y : Word (width q r), Accept (wrap cs q r) y) ↔
    ∀ x : Word q, Accept cs x := by
  refine ⟨fun h x => (plug_accept cs r x).mp (h _),?_⟩
  exact fun h y => (accepts cs y).mpr (fun _ => h _)

def freeWitness (cs : Raw) (y : Word (width q r)) : Val :=
  witness cs y (fill (read y))

theorem ball_witness (cs : Raw) (y : Word (width q r)) (b : Bool)
    (near : hamming y (fun _ => b)<r) :
    (∀ j : Fin (width q r), freeWitness cs y j.val=y j) ∧
      Valid (wrap cs q r) (freeWitness cs y) :=
  automatic cs y (ball_inactive y b near)

theorem ball (cs : Raw) (y : Word (width q r)) (b : Bool)
    (near : hamming y (fun _ => b)<r) :
    Accept (wrap cs q r) y :=
  ⟨_,ball_witness cs y b near⟩

theorem endpoint (cs : Raw) (q r : Nat) (hr : 1≤r) (b : Bool) :
    Accept (wrap cs q r) (fun _ : Fin (width q r) => b) :=
  ball (q:=q) (r:=r) cs _ b (by rw [hamming_self]; omega)

theorem ball_sharp (q r : Nat) (b : Bool) :
    ∃ y : Word (width q r), hamming y (fun _ => b)=r ∧ ¬Accept (wrap [[]] q r) y := by
  refine ⟨plug r (fun _ : Fin q => b),?_,?_⟩
  · rw [monochrome,hamming_self,Nat.zero_add]
  rw [plug_accept]
  rintro ⟨_,_,h⟩
  obtain ⟨_,m,_⟩ := h [] (List.mem_cons_self _ _)
  contradiction

end LoopLock.Quant.Guard
#print axioms LoopLock.Quant.Guard.bad_bijection
#print axioms LoopLock.Quant.Guard.bad_isometry
#print axioms LoopLock.Quant.Guard.forall_iff
#print axioms LoopLock.Quant.Guard.ball_witness
#print axioms LoopLock.Quant.Guard.endpoint
#print axioms LoopLock.Quant.Guard.ball_sharp

