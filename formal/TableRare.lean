-- SPDX-License-Identifier: MIT
-- 一个不能延拓的通用赋值对应且只对应一张超出预算的有限表。
import TableMiddle
namespace LoopLock.Quant.Middle
open ThreeWay (differences ham)
open PuzzleLogic (Number)
variable {cs : SAT.Raw} {q d : Nat} {A B : Board}
set_option maxHeartbeats 900000

open PuzzleLogic (words words_list words_size bitsHaveNumber)
def fails (cs : SAT.Raw) (q d : Nat) (l : List Cell) :=
  printed (wrap cs q d) (dim q d) l ∧ ¬pass (size cs q d) (cap cs q d) l

theorem move_count (cs : SAT.Raw) (hd : 1≤d) {m : Nat}
    (a : Number (fun x : Guard.Word q => ¬Accept cs x) m) :
    Number (fun y : Guard.Word (dim q d) => ¬Accept (wrap cs q d) y) m := by
  obtain ⟨xs,⟨u,f⟩,rfl⟩ := a
  have inj (x y : Guard.Word q) (e : pack d x=pack d y) : x=y :=
    (read_pack hd x).symm.trans ((congrArg read e).trans (read_pack hd y))
  refine ⟨xs.map (pack d),⟨u.map _ inj,?_⟩,by simp⟩
  intro y
  constructor
  · intro m
    obtain ⟨x,z,rfl⟩ := List.mem_map.mp m
    exact mt (pack_accept cs hd x).mp ((f _).mp z)
  intro b
  have w := (bad_iff cs hd y).mp b
  exact List.mem_map.mpr ⟨_,(f _).mpr w.2,w.1.symm⟩

theorem bad_count (h : SAT.Three cs) (q : Nat) (hd : 1≤d) (m : Nat) :
    Number (fails cs q d) m ↔ Number (fun x : Guard.Word q => ¬Accept cs x) m := by
  have eq := rejected (dim q d) (three h q d)
  refine ⟨?_,fun c => (eq _).mpr (move_count _ hd c)⟩
  intro t
  obtain ⟨j,a⟩ := bitsHaveNumber (fun x : Guard.Word q => ¬Accept cs x)
  exact (Number.unique (move_count cs hd a) ((eq _).mp t)) ▸ a

theorem rare (h : SAT.Three cs) (q : Nat) (hd : 1≤d) :
    Number (printed (wrap cs q d) (dim q d)) (2^(2*d*q)) ∧
    ∃ m, m≤2^q ∧ Number (fails cs q d) m := by
  have dim_eq : 2*d*q=dim q d := by rw [Nat.mul_assoc,Nat.two_mul,dim]
  rw [dim_eq]
  obtain ⟨m,a⟩ := bitsHaveNumber (fun x : Guard.Word q => ¬Accept cs x)
  refine ⟨census _ (three h q d),m,?_,(bad_count h q hd m).mpr a⟩
  obtain ⟨xs,⟨u,_⟩,rfl⟩ := a
  rw [←words_size q]
  exact u.shorter (fun x _ => ((words_list q).2 x).mpr trivial)

#print axioms bad_count
#print axioms rare
end LoopLock.Quant.Middle

