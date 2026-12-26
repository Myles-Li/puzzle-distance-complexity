-- SPDX-License-Identifier: MIT
-- 对任意全部变量均出现的正恰一真公式，自动生成三次图及精确落点表。
import RibbonJoined
import FrameIntegrated
import RibbonSweepProof
namespace Weave
open RibbonLayout Frame Ribbon Bosboom DirectedTRVB
variable {X C : Type} [DecidableEq X] [DecidableEq C]
  (f : Formula X C) (xs : Enum X) (cs : Enum C) (x : X) (j₀ : C)

def task : Job X C :=
  ⟨spec f xs cs x j₀,Bridge.columns (grid f xs cs),constraints f cs,supported f xs cs⟩

theorem named :
    keys (prepare f xs cs) = (top f xs cs).seq.map straight := by
  simp [keys,prepare,List.map_map,Function.comp_def,startItem,straight]
  rfl

theorem ports :
    pairs (prepare f xs cs) = todo f xs cs := by
  simp [pairs,prepare,List.map_map,Function.comp_def,startItem,todo]

def ready (live : Used f) :
    Closed (task f xs cs x j₀) ((top f xs cs).seq.map straight) 0 0 := by
  let b := task f xs cs x j₀
  let q := @ArcNet.Plan.start _ (base b.u.order) (constraints f cs)
  let p := q.reorder (s := pairs (prepare f xs cs)) (by rw [ports]; exact table f xs cs)
  have rem : Remembers (basePlaces b.u.order) id := by intro v w; simp [basePlaces]
  exact ⟨Node X C,inferInstance,
    ⟨_,_,_,basePlaces b.u.order,p,named f xs cs,startSlots f xs cs x j₀ live,
      rem,rfl,rfl⟩,base_fixed _ _⟩

theorem guiding :
    Sweep (Connected (task f xs cs x j₀).u (task f xs cs x j₀).cs)
      0 (script f xs cs) ((top f xs cs).seq.map straight) := by
  apply sweep_explicit (aligns f xs cs)
  · intro l z r h
    exact (pos_split (top f xs cs).clean h).1
  · intro l z r h
    change lowerColumn cs z + 1 + l.length = (slots cs).seq.length
    rw [lowerColumn,(pos_split (slots cs).clean h).1,h,List.length_append,List.length_cons]
    omega
  · exact (listSize f xs cs).symm
  · rfl

def compiled (live : Used f) :
    Joined (task f xs cs x j₀) ((slots cs).seq.length+4*(grid f xs cs).length)
      (grid f xs cs).length := by
  let z := run (script f xs cs) (guiding f xs cs x j₀) (ready f xs cs x j₀ live)
  obtain ⟨_,_,a,b⟩ := (aligns f xs cs).sizes
  exact (z.resize rfl (by rw [Nat.zero_add,a,b]) (by rw [Nat.zero_add,b])).finish

end Weave
#print axioms Weave.compiled

