-- SPDX-License-Identifier: MIT
-- 每次细分产生一个新段，单段贡献中间点数加一。
import MDLayCost
namespace MDGrid
open MDScene DirectedTRVB Rope
variable {T C X : Type}

theorem apart_from_fresh {A : Type} {l : List A} (a : Fresh l) : Apart l := by
  induction l with
  | nil => trivial
  | cons x l ih => exact ⟨a.1,ih a.2⟩

theorem Rope.Aligned.size {p : Target T C X} {s d : Wide T C X} {r : Rope X}
    (a : Aligned p d s r) :
    mass (fun i => (p i).1.mid.length + 1) (starts s r) + r.marks.length + 1 = r.cells.length := by
  induction r generalizing s with
  | done b =>
    rw [starts,mass.cons,show p s=(b,d) from a]
    simp [Rope.marks,Rope.cells,mass.nil,Part.cells]
  | more b z t ih =>
    have x := ih a.2
    rw [starts,mass.cons,a.1]
    simp only [starts,Rope.marks,List.map_cons,Rope.cells,Part.cells,
      List.length_append,List.length_cons,List.length_nil] at x ⊢
    omega

variable [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def origins (e : Pin T C) : List (WidePin N) := starts (low e) (cable N e)

def departures : Enum (WidePin N) where
  seq := gather (origins N) (pins N).seq
  every i := mem_gather.mpr ⟨home N i,(pins N).every _,(sound N).issue i⟩
  clean := by
    refine apart_gather (pins N).clean (fun z => some (home N z)) ?_ ?_
    · intro i
      exact ⟨low_absent _ _,apartImg (apart_from_fresh
        ((cable_linked N i).clean (cable_clean N i))) (fun _ _ eq => high_inj eq)⟩
    intro i z m
    exact congrArg some (((sound N).begins z).mp m)

def channels : Enum (Crossing N × Bool) where
  seq := gather (fun i => (cable N i).marks) (pins N).seq
  every z := mem_gather.mpr ⟨source N z,(pins N).every _,cable_cover N z⟩
  clean := apart_gather (pins N).clean (fun z => some (source N z))
    (fun i => apart_from_fresh ((cable_linked N i).clean (cable_clean N i)))
    (fun _ _ m => congrArg some ((sound N).marked m))

theorem via_count :
    (channels N).seq.length = 2*(crossings N).seq.length := by
  let e := pair (crossings N) tf
  have h := mass.eq (fun _ => 1) (channels N) e
  rw [mass.const,mass.const,Nat.one_mul,Nat.one_mul] at h
  exact h.trans (pair_length _ _)

theorem departures_count : (departures N).seq.length =
    (pins N).seq.length + 2*(crossings N).seq.length := by
  have h (l : List (Pin T C)) : (gather (origins N) l).length =
      l.length + (gather (fun i => (cable N i).marks) l).length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [gather,gather,List.length_append,List.length_append,ih]
      simp only [origins,starts,List.length_cons,List.length_map]
      omega
  rw [← via_count]
  exact h _

theorem equal_charge (b : Bool) :
    mass (fun i => mass (extra b) (cable N i).marks) (pins N).seq =
    2*(crossings N).seq.length := by
  have h : mass (extra b) (channels N).seq = mass (extra b) (pair (crossings N) tf).seq :=
    mass.eq _ _ _
  change mass _ (gather (fun i => (cable N i).marks) (pins N).seq) =
    mass _ (gather (fun x => tf.seq.map (Prod.mk x)) (crossings N).seq) at h
  rw [mass.collect,mass.collect] at h
  have one (x : Crossing N) : mass (extra b) (tf.seq.map (Prod.mk x))=2 := by
    cases b <;> rfl
  rw [h,mass.same one,mass.const]

def edgeCost (i : WidePin N) := ((layout N).mid i).length+1

theorem line_balance (e : Pin T C) :
    (mass (edgeCost N) (origins N e)+1) + mass (extra false) (cable N e).marks =
      (17*blockCost N e+endsCost N e) + mass (extra true) (cable N e).marks := by
  have a : mass (edgeCost N) (origins N e)+(cable N e).marks.length+1 =
      (cable N e).cells.length := ((sound N).agree e).size
  have b := cable_count N e
  omega

end MDGrid
#print axioms MDGrid.line_balance
#print axioms MDGrid.departures_count
