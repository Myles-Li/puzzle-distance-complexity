-- SPDX-License-Identifier: MIT
import MDBExtra
import MDFTripleRows
/-!
直接从三槽输入记录生成扩展公式及指定赋值表。每条原子句写四条，
无需查看同名变量的其他出现。低开销来自保留所有三槽位置。
-/
namespace MDBudget.Extra
open MDFlow MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {I J : Type}

abbrev Record (I J : Type) := FromTriple.Row (Var I J) (Row I J)
abbrev Data (I J : Type) := FromTriple.Formula (Var I J) (Row I J)
abbrev Bits (I J : Type) := List (Var I J × Bool)

def tie (i : I) : Record I J := (.inl i,(none,false),(x i,false),(x i,false))

def bundle (r : FromTriple.Row I J) : Bill (List (Record I J)) :=
  let (j,a,b,c) := r
  ⟨[(.inr (j,none),(none,true),(y j,true),(x c.1,c.2)),
    (.inr (j,some .a),(x a.1,!a.2),(y j,true),(y j,true)),
    (.inr (j,some .b),(x b.1,!b.2),(y j,true),(y j,true)),
    (.inr (j,some .c),(x a.1,a.2),(x b.1,b.2),(y j,false))],4⟩

def names (a : FromTriple.Formula I J) :=
  Output.opt (Output.both (Bill.one a.atoms) (Output.tag (Bill.one a.clauses) Prod.fst))

def rows (a : FromTriple.Formula I J) : Bill (List (Record I J)) :=
  Output.cat (Output.tag (Bill.one a.atoms) tie) (Bill.gather bundle a.clauses)

def bit (r : FromTriple.Row I J) : Var I J × Bool :=
  (y r.1,decide (false=r.2.1.2) || decide (false=r.2.2.1.2))

def witness (a : FromTriple.Formula I J) : Bill (Bits I J) :=
  Output.push (none,true) (Output.cat (Output.tag (Bill.one a.atoms) (fun i => (x i,false)))
    (Output.tag (Bill.one a.clauses) bit))

def build (a : FromTriple.Formula I J) : Bill (Data I J × Bits I J) :=
  let u := names a
  let v := rows a
  let w := witness a
  ⟨(⟨u.val,v.val⟩,w.val),u.time+v.time+w.time+1⟩

variable (F : MDFlow.Triple I J)

theorem names_ok :
    (names (FromTriple.encode F)).val=(add F).atoms.seq ∧
    (names (FromTriple.encode F)).time ≤ 6*n F+6*m F+19 := by
  simp only [names,FromTriple.encode,Output.opt_val,Output.opt_time,Output.both_val,
    Output.both_time,Output.tag_val,Output.tag_time,Bill.one,List.length_map,
    List.length_append,n,m]
  constructor
  · simp [add,MDFlow.optional,union,List.map_map,Function.comp_def,FromTriple.row]
  omega

theorem bundle_val (js : List J) :
    (Bill.gather bundle (js.map (FromTriple.row F))).val =
      ((gather (fun j => (MDFlow.optional places).seq.map (Prod.mk j)) js).map
        (fun t => FromTriple.row (add F) (.inr t))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,Bill.gather,gather,List.map_append,ih]
    rfl

theorem rows_ok :
    (rows (FromTriple.encode F)).val=(FromTriple.encode (add F)).clauses ∧
    (rows (FromTriple.encode F)).time ≤ 4*n F+14*m F+6 := by
  have h := Bill.gather_time (bundle (I:=I) (J:=J)) (F.clauses.seq.map (FromTriple.row F)) 4 4
    (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  rw [List.length_map] at h
  simp only [rows,FromTriple.encode,Output.cat,Output.tag_val,Output.tag_time,
    Bill.one,List.length_map,n,m]
  constructor
  · rw [bundle_val]
    simp only [add,union,pairs,List.map_append,List.map_map,Function.comp_def]
    rfl
  omega

theorem witness_ok :
    (witness (FromTriple.encode F)).val=
      (add F).atoms.seq.map (fun i => (i,encode F none i)) ∧
    (witness (FromTriple.encode F)).time ≤ 4*n F+2*m F+10 := by
  simp only [witness,FromTriple.encode,Output.push,Output.cat,Output.tag_val,Output.tag_time,
    Bill.one,List.length_map,n,m]
  constructor
  · simp only [add,MDFlow.optional,union,List.map_append,List.map_map,List.map_cons,
      Function.comp_def]
    rfl
  omega

def cap (d k : Nat) := 14*d+22*k+36

theorem built :
    (build (FromTriple.encode F)).val=
      (FromTriple.encode (add F),(add F).atoms.seq.map (fun i => (i,encode F none i))) ∧
    (build (FromTriple.encode F)).time ≤ cap (n F) (m F) := by
  have a := names_ok F
  have b := rows_ok F
  have c := witness_ok F
  simp only [build,a.1,b.1,c.1,cap]
  exact ⟨rfl,by omega⟩

#print axioms built
end MDBudget.Extra
