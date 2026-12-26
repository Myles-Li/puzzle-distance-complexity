-- SPDX-License-Identifier: MIT
-- 顺序写出四张表。长列表传递表头，扫描、反向、追加均在相应阶段的预算中。
import MDTableTrace
namespace MDGrid.Tables
open MDScene DirectedTRVB MDBudget
variable {A B Z T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def fixtures (m : Nat) (zs : List (Mark N)) : Bill (List (Mount N)) :=
  let ts : List (Mount N) := N.taps.seq.map (fun t => (Sum.inl t, MDGrid.mount N (some (.inl t))))
  let cs : List (Mount N) := N.clocks.seq.map (fun c => (Sum.inr (Sum.inl c), MDGrid.mount N (some (.inr c))))
  let xs : List (Mount N) := zs.map (fun z => (Sum.inr (Sum.inr z.port),z.unit))
  ⟨ts ++ (cs ++ xs),128*((m+1)*(m+1)+zs.length+1)⟩

theorem fixtures_eq (m : Nat) :
    (fixtures N m ((crossings N).seq.map (mark N))).val=(spec N).mounts := by
  simp only [fixtures,spec,nodes,MDFlow.union,List.map_append,List.map_map,Function.comp_def]
  rfl

theorem gather_map (f : B → Z) (g : A → List B) (l : List A) :
    (gather g l).map f = gather (fun a => (g a).map f) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [gather,List.map_append,ih,gather]

theorem gather_of_map (f : B → List Z) (g : A → B) (l : List A) :
    gather f (l.map g) = gather (fun a => f (g a)) l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,gather,ih,gather]

/-- 每根线至多三段各 w 块。每块查址、读表、反射、物化模板、拼接及扫描有固定预算。
    两端引线至多 83 格，各自编号扫描至多 m+1 项。 -/
def pages (w m : Nat) (db : Directory N) (l : List (Arc N)) : Bill (List (Page N)) :=
  Bill.each (fun x => ⟨page N w db x,1024*(3*w+m+2)⟩) l

theorem pages_eq (m : Nat) :
    (pages N (width N) m (reference N) (headers N).val).val =
      (pins N).seq.map (ideal N) := by
  rw [pages,Bill.each_val,header_list,List.map_map]
  exact congrArg (fun f => List.map f (pins N).seq) (funext (fun i => page_eq N (arc N i)))

def package (zs : List (Mark N)) (ps : List (Page N)) (ms : List (Mount N)) :
    Bill (Data N) :=
  let x := zs.map Mark.port
  let legs := gather Page.line ps
  let via := ps.map Page.via
  ⟨⟨x,legs,via,ms⟩,32*(zs.length+ps.length+legs.length+1)⟩

theorem legs_eq :
    gather Page.line ((pins N).seq.map (ideal N)) = (spec N).legs := by
  change _ = (gather (origins N) (pins N).seq).map (leg N)
  rw [gather_of_map,gather_map]
  rfl

theorem package_eq :
    (package N ((crossings N).seq.map (mark N))
      ((pins N).seq.map (ideal N)) (spec N).mounts).val=spec N := by
  simp only [package,legs_eq,List.map_map]
  change Data.mk ((crossings N).seq.map id) _ _ _=_
  rw [List.map_id]
  rfl

def build : Bill (Data N) :=
  let h := headers N
  let w := width N
  let m := h.val.length
  let z := allMarks N h.val
  let d := directory N w z.val
  let f := fixtures N m z.val
  let p := pages N w m d.val h.val
  let o := package N z.val p.val f.val
  ⟨o.val,h.time+z.time+d.time+f.time+p.time+o.time+16*(m+1)⟩

theorem filled :
    (directory N (width N) (allMarks N (headers N).val).val).val=reference N := by
  rw [marks_spec]; rfl

theorem generated : (build N).val=spec N := by
  dsimp only [build]
  rw [filled,pages_eq,marks_spec,fixtures_eq,package_eq]

end MDGrid.Tables
#print axioms MDGrid.Tables.generated
