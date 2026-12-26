-- SPDX-License-Identifier: MIT
import MDVLimits
import MDTableSpec
import MDBScan
/-!
设计表的大小由实际曼哈顿和 M 控制。这里保留线性顺序查找，
因而无需额外假定门号、端口号已有随机访问的表。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid MDGrid.Tables OptimalSearch
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2000
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def size := amount (printing N)

theorem area : 25*size N≤(layout N).n*(layout N).n ∧
    (layout N).n*(layout N).n≤68*size N := by
  have h := area_ratio N
  dsimp only at h
  rw [(printed N).score] at h
  exact h

theorem requests : Script.requests N + 1 ≤ size N := Script.request_bound N

theorem keys_short : (units N).seq.length≤size N := by
  have h := requests N
  rw [Script.requests] at h
  rw [units_size]
  omega

theorem table_size : (spec N).legs.length ≤ size N ∧
    (spec N).mounts.length ≤ size N ∧ (spec N).via.length ≤ size N := by
  have h := keys_short N
  rw [units_size] at h
  simp only [spec,nodes,List.length_map,departures_count,pins_len,MDFlow.union_size]
  omega

theorem in_total {A : Type} (x : A) (l : List A) (f : A → Nat) (m : x∈l) :
    f x ≤ total (l.map f) := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    rw [List.map_cons,total]
    rcases List.mem_cons.mp m with rfl|q
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih q) (Nat.le_add_left _ _)

theorem mid_short (i : WidePin N) : ((layout N).mid i).length+1≤size N := by
  let e := MDCalls.wires N (crossings N)
  have h := in_total i e.seq (fun z => ((layout N).mid z).length+1) (e.every i)
  rw [size,printing_amount]
  exact Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ 2))

theorem road_length (a b : Cell) (mid : List Cell) :
    (roadTiles a mid b).length=mid.length+1 := by
  induction mid generalizing a with
  | nil => rfl
  | cons x l ih => rw [roadTiles,List.length_cons,ih,List.length_cons]

theorem gate_length (g : Node T C (Crossing N)) :
    (mounted N.guard (fixtures N) g).tiles.length ≤
      amount (mounted N.guard (fixtures N) g).tiles := by
  rw [MDCalls.mass]
  simp only [mounted,Mount.install,Mount.map,List.length_map]
  rcases g with (t|_|_)
  · simp only [piece]; split <;> decide
  · exact Nat.le_refl 4
  exact (by decide : 6≤8)

theorem short_local (i : Units T C (Crossing N)) :
    (depot (layout N) N.guard (fixtures N) i).tiles.length ≤
      amount (depot (layout N) N.guard (fixtures N) i).tiles := by
  rcases i with g|j
  · exact gate_length N g
  rw [depot,road_amount ((ready N).link j)]
  exact Nat.le_of_eq (road_length _ _ _)

theorem stock_length : (printing N).length≤size N := by
  let D := figure (units N) (ready N) (installed N)
  have init (i) : (D.init i).length ≤ amount (D.init i) := short_local N i
  have parts (l) : (pack D.init l).length ≤ amount (pack D.init l) := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      rw [pack,List.length_append,stock_append]
      exact Nat.add_le_add (init i) ih
  change (shell D.base).length ≤ amount (shell D.base)
  rw [shell_amount,shell,List.length_cons,List.length_cons]
  exact Nat.add_le_add_right (parts D.ids) 2


/-- 每个下游读取只允许看实际表中的一行。 -/
abbrev Info := Cell × Cell × List Cell × WidePin N

def post (b : Data N) (i : WidePin N) : Bill (Info N) :=
  Bill.seek i ((0,0),(0,0),[],none) b.legs

def fixture (b : Data N) (g : Node T C (Crossing N)) : Bill MDVisit.Mount :=
  Bill.seek g ⟨(0,0),false,false⟩ b.mounts

def via (b : Data N) (p : MDGrid.Pin T C) :=
  Bill.seek p [] b.via

theorem post_ok (i : WidePin N) :
    (post N (spec N) i).val=((layout N).inp i,(layout N).outp i,
      (layout N).mid i,(split N).next i) ∧ (post N (spec N) i).time≤size N+1 := by
  refine ⟨?_,Nat.le_trans (Bill.seek_time _ _ (spec N).legs)
    (Nat.add_le_add_right (table_size N).1 1)⟩
  exact Bill.seek_spec i ((0,0),(0,0),[],none) (departures N).seq
    (fun i => ((layout N).inp i,(layout N).outp i,(layout N).mid i,(split N).next i))
    ((departures N).every i)

theorem fixture_ok (g : Node T C (Crossing N)) :
    (fixture N (spec N) g).val=fixtures N g ∧ (fixture N (spec N) g).time≤size N+1 := by
  exact ⟨Bill.seek_spec g _ _ (fixtures N) ((nodes N).every g),
    Nat.le_trans (Bill.seek_time _ _ (spec N).mounts)
      (Nat.add_le_add_right (table_size N).2.1 1)⟩

theorem via_ok (p : MDGrid.Pin T C) :
    (via N (spec N) p).val=(split N).via p ∧ (via N (spec N) p).time≤size N+1 := by
  exact ⟨Bill.seek_spec p _ _ (split N).via ((pins N).every p),
    Nat.le_trans (Bill.seek_time _ _ (spec N).via)
      (Nat.add_le_add_right (table_size N).2.2 1)⟩

#print axioms stock_length
#print axioms post_ok


end MDBudget.Output
