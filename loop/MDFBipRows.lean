-- SPDX-License-Identifier: MIT
-- 计数支路从显式二部图的三张表开始。每一行给出边的名字和两个端点。
import MDFWireBill
import MDFBipartite
namespace MDBudget.Bipartite
open MDFlow MDScene MDFlow.Bip DirectedTRVB Port
open MDBudget.Input (mapB map_ok append append_ok unionB union_ok optionalB optional_ok
  collect collect_val collect_time linksB links_ok flatten flat_size flat_edge flat_lookup)
variable {L R E : Type}

abbrev Line (L R E : Type) := E × L × R

structure GraphData (L R E : Type) where
  left : List L
  right : List R
  edges : List (Line L R E)

def line (G : Graph L R E) (e : E) : Line L R E := (e,G.fst e,G.snd e)

def encode (G : Graph L R E) : GraphData L R E :=
  ⟨G.left.seq,G.right.seq,G.edges.seq.map (line G)⟩

def v (G : Graph L R E) := G.left.seq.length+G.right.seq.length+1
def e (G : Graph L R E) := G.edges.seq.length

theorem tap_len (G : Graph L R E) : (taps G).seq.length=v G := by
  rw [taps,optional_size,union_size,v]

def tapB (a : GraphData L R E) :=
  optionalB (unionB (.one a.left) (.one a.right))

theorem taps_ok (G : Graph L R E) :
    (tapB (encode G)).val=(taps G).seq ∧ (tapB (encode G)).time≤5*v G+3 := by
  obtain ⟨a,b⟩ := union_ok (.one G.left.seq) (.one G.right.seq) G.left G.right rfl rfl
  obtain ⟨c,d⟩ := optional_ok _ _ a
  rw [b,union_size] at d
  dsimp only [Bill.one] at d
  refine ⟨c,?_⟩
  change (optionalB (unionB (.one G.left.seq) (.one G.right.seq))).time≤_
  dsimp only [Bill.one]
  rw [d,v]
  omega

def mainB (p : List (Tap L R)) : Bill (List (Event L R E)) :=
  let a := mapB (fun t => tap t false) p
  let b := mapB (fun t => tap t true) p
  let c := append a.val b.val
  ⟨c.val,a.time+b.time+c.time+1⟩

theorem main_ok (G : Graph L R E) :
    (mainB (E:=E) (taps G).seq).val=main G ∧
    (mainB (E:=E) (taps G).seq).time=5*v G+4 ∧
    (mainB (E:=E) (taps G).seq).val.length=2*v G := by
  dsimp only [mainB]
  simp only [(append_ok _ _).1,(append_ok _ _).2,(map_ok _ _).1,(map_ok _ _).2,
      List.length_append,List.length_map,tap_len]
  exact ⟨rfl,by omega,by omega⟩

variable [DecidableEq L] [DecidableEq R]

def select (t : Tap L R) (r : Line L R E) : List (Event L R E) :=
  (if some (some (Sum.inl r.2.1))=some t then [clock r.1 false] else []) ++
  (if some (some (Sum.inr r.2.2))=some t then [clock r.1 true] else [])

theorem select_len (t : Tap L R) (r : Line L R E) : (select t r).length≤2 := by
  unfold select
  split <;> split <;> simp

theorem body_eq (G : Graph L R E) (t : Tap L R) (xs : List E) :
    gather (select t) (xs.map (line G))=
      ((gather (fun i => [(i,false),(i,true)]) xs).map
       (fun p => clock (T:=Tap L R) p.1 p.2)).filter
         (fun p => decide (parent G (some p)=some t)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,gather,ih,gather]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.filter_cons,decide_eq_true_eq]
    dsimp only [select,line,parent]
    split <;> split <;> rfl

def bodyB (a : GraphData L R E) (t : Tap L R) :=
  collect (fun row => .one (select t row)) a.edges

theorem body_ok (G : Graph L R E) (t : Tap L R) :
    (bodyB (encode G) t).val=(hosts G).filter (fun p => decide (parent G (some p)=some t)) ∧
    (bodyB (encode G) t).time≤5*e G+1 ∧
    (bodyB (encode G) t).val.length≤2*e G := by
  have a : (bodyB (encode G) t).val=(hosts G).filter
      (fun p => decide (parent G (some p)=some t)) := by
    rw [bodyB,collect_val]
    exact body_eq G t G.edges.seq
  have b := collect_time (fun row => .one (select t row)) (encode G).edges 3
    (by intro row _;dsimp only [Bill.one];have u := select_len t row;omega)
  have y : (encode G).edges.length=e G := List.length_map _ _
  rw [y] at b
  refine ⟨a,b,?_⟩
  rw [a]
  have s : (hosts G).length=2*e G := by rw [hosts,List.length_map,double_size,e]
  rw [←s]
  exact distinct_le (apart_keep (hosts_clean G) _) (fun _ h => (List.mem_filter.mp h).1)

#print axioms body_ok
end MDBudget.Bipartite
