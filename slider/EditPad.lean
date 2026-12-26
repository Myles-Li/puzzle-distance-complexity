-- SPDX-License-Identifier: MIT
import LoopQMiddle

/-! 在前 q 个可见位的后面插入 t 个哑位，整体后移存在变量。 -/
namespace LoopLock.Quant.EditPad
open SAT (Raw Three Literal)
variable {q t : Nat} {cs : Raw}

def place (q t : Nat) (z : Int) := if z<q then z else z+t
def relabel (q t : Nat) (a : Literal) : Literal := (place q t a.1,a.2)
def pad (cs : Raw) (q t : Nat) := cs.map (List.map (relabel q t))

theorem three (h : Three cs) (q t : Nat) : Three (pad cs q t) := by
  intro c m
  obtain ⟨l,u,rfl⟩ := List.mem_map.mp m
  rw [List.length_map]
  exact h l u

theorem length (cs : Raw) (q t : Nat) : (pad cs q t).length=cs.length := List.length_map _ _

theorem valid (cs : Raw) (q t : Nat) (a : Int → Bool) :
    Valid (pad cs q t) a ↔ Valid cs (fun z => a (place q t z)) := by
  constructor
  · intro h c m
    obtain ⟨p,u,e⟩ := h _ (List.mem_map.mpr ⟨c,m,rfl⟩)
    obtain ⟨v,b,rfl⟩ := List.mem_map.mp u
    exact ⟨v,b,e⟩
  intro h l m
  obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,b,e⟩ := h _ u
  exact ⟨_,List.mem_map.mpr ⟨v,b,rfl⟩,e⟩

def take (w : Guard.Word (q+t)) : Guard.Word q :=
  fun i => w ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right q t)⟩

def extend (q t : Nat) (w : Guard.Word (q+t)) (v : Int → Bool) (i : Int) :=
  if i<q then v i else if i<↑(q+t) then Guard.get w i.toNat else v (i-t)

theorem retraction (w : Guard.Word (q+t)) (v : Int → Bool) :
    (fun z => extend q t w v (place q t z))=v := by
  funext z
  by_cases small : z<q
  · rw [place,if_pos small,extend,if_pos small]
  rw [place,if_neg small,extend,if_neg (by omega),if_neg (by omega),Int.add_sub_cancel]

theorem accepts (cs : Raw) (q t : Nat) (w : Guard.Word (q+t)) :
    Accept (pad cs q t) w ↔ Accept cs (take w) := by
  constructor
  · rintro ⟨a,e,b⟩
    refine ⟨_,?_,(valid _ _ _ _).mp b⟩
    intro i
    rw [place,if_pos (by omega)]
    exact e ⟨i.val,by omega⟩
  rintro ⟨v,e,b⟩
  refine ⟨extend q t w v,?_,(valid _ _ _ _).mpr (by rw [retraction]; exact b)⟩
  intro i
  by_cases small : i.val<q
  · rw [extend,if_pos (by omega)]
    exact e ⟨i.val,small⟩
  rw [extend,if_neg (by omega),if_pos (by omega),Int.toNat_ofNat,Guard.get,dif_pos i.isLt]

theorem ignores (cs : Raw) (w : Guard.Word 2) :
    Accept (pad cs 0 2) w ↔ ∃ a, Valid cs a := by
  rw [accepts cs 0 2]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,fun i => Fin.elim0 i,h⟩⟩

#print axioms three
#print axioms accepts
#print axioms ignores

end LoopLock.Quant.EditPad
