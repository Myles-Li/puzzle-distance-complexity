-- SPDX-License-Identifier: MIT
-- 编译一次点号与标记表。过滤普通点时每次仅比较已有整数，避免隐式重复构图。
import LoopQPrepare
namespace LoopLock.Quant.Program
open Network Sparse
open SAT (Raw Formula Node Three)
open SAT.Node Network.Pin
set_option maxHeartbeats 900000
variable {q : Nat}

@[noinline] def exclude (pins xs : List Int) := xs.filter (fun x => decide (x∉pins))

@[noinline] def by_labels (cs : Raw) (q : Nat) (w : List Node) (l : List (Pin Node))
    (a : Node → Node → Bool) : Family.Net (Fin q) :=
  let p := fun i : Fin q => code l (O (K (key cs i)))
  let r := fun (i : Fin q) (b : Bool) => code l (I (branch (key cs i) b))
  { base := exclude ((ids q).map p) (nodes l)
    ids := ids q
    pin := p
    dest := r
    core := compiled w a }

def make (cs : Raw) (q : Nat) : Family.Net (Fin q) :=
  let w := whole cs q
  by_labels cs q w (expand w) (prepared cs q).test

theorem make_eq (cs : Raw) (q : Nat) : make cs q=net cs q := by
  rw [make,prepared_eq]
  rfl

def produce (cs : Raw) (x : Fin q → Bool) (pi : List Int) :=
  quick (make cs q) x pi

theorem produce_eq {cs : Raw} (h : Three cs) (x : Fin q → Bool) (pi : List Int) :
    produce cs x pi=emit cs x pi := by
  rw [produce,make_eq]
  exact output_eq h x pi

def fromBits (cs : Raw) {d : Nat} (y : Guard.Word (Middle.dim q d)) :=
  produce (Middle.wrap cs q d) y (Middle.plainOrder cs y)

theorem fromBits_ok {cs : Raw} {d : Nat} (h : Three cs) (hd : 1≤d)
    {y : Guard.Word (Middle.dim q d)} (a : ¬Middle.Matches y) :
    LegalLength (Middle.wrap cs q d) y (fromBits cs y) 0 := by
  rw [fromBits,produce_eq (Middle.three h q d)]
  exact automatic_ok h hd a

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.make
#print axioms LoopLock.Quant.Program.make_eq
#print axioms LoopLock.Quant.Program.fromBits
#print axioms LoopLock.Quant.Program.fromBits_ok
