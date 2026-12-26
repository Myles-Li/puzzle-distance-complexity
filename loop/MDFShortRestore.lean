-- SPDX-License-Identifier: MIT
-- 汇总入口。从纯整数记录输出按行数组与方向串，从任何接受字恢复唯一原始赋值。
import MDFMoreCost
import MDFNamedExamples
import MDFEvaluate
namespace MDBudget.Named
open MDJoin PriorityBoard
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 6000
variable (s : Form) (b : Bool) (h : Well s) (p : Puzzle)

theorem answer_names (x : Name s → Bool) :
    (answer s x).map Prod.fst=s.names := by
  rw [answer,List.map_map]
  exact (names_ok s).1

theorem answer_unique (good : Well s) (x y : Name s → Bool) (e : answer s x=answer s y) : x=y := by
  funext i
  have a : i∈(listNames s).val := (atoms s good).every i
  have t : (i.val,x i)∈answer s y := by
    rw [←e]
    exact List.mem_map.mpr ⟨i,a,rfl⟩
  obtain ⟨j,_,k⟩ := List.mem_map.mp t
  obtain ⟨i,u⟩ := i
  obtain ⟨j,v⟩ := j
  have d : j=i := (Prod.mk.inj k).1
  subst j
  exact (Prod.mk.inj k).2.symm

theorem decoded (e : (issue s b).val=some p) (v : List (Bool × Bool))
    (ok : (witness b p v).val=true) :
    let z := FromShort.readBits p.n s.names b (v.map Test.symbol)
    z.time=2*v.length+5*s.names.length+13 ∧
    ∃ x,Satisfies s x ∧ z.val=some (answer s x) ∧
      binary (word (source s h) b x)=v ∧
      ∀ y,Satisfies s y → binary (word (source s h) b y)=v → y=x := by
  obtain ⟨a,x,d,k,l⟩ := tracked s h b p v e ok
  have t : word (source s h) b x=v.map Test.symbol := l
  refine ⟨a,x,d,k,?_,?_⟩
  · rw [t,encode_decode]
  intro y w q
  apply one_to_one _ b y x ((direct s h y).mpr w) ((direct s h x).mpr d)
  rw [t,←q,decode_encode]

theorem written (e : (issue s b).val=some p) (x : Name s → Bool) (a : Satisfies s x) :
    let ds := word (source s h) b x
    (witness b p (binary ds)).val=true ∧
    (FromShort.readBits p.n s.names b ds).val=some (answer s x) := by
  have q := sends (source s h) b x ((direct s h x).mpr a)
  have r := Option.some.inj (e.symm.trans (accepted s b h).1)
  have f : (witness b p (binary (word (source s h) b x))).val=true := by
    rw [r]
    exact q
  refine ⟨f,?_⟩
  obtain ⟨_,y,_,g,_,v⟩ := decoded s b h p e _ f
  have t := v x a rfl
  rw [decode_encode,←t] at g
  exact g

theorem explicit (e : (issue s b).val=some p) :
    ∃ u : Well s,
      (∀ x,Satisfies s x → (witness b p (binary (word (source s u) b x))).val=true) ∧
      (∀ v,(witness b p v).val=true →
        ∃ x,Satisfies s x ∧ binary (word (source s u) b x)=v ∧
          (FromShort.readBits p.n s.names b (v.map Test.symbol)).val=some (answer s x)) := by
  have u : Well s := by
    apply Classical.byContradiction
    intro k
    rw [(reject s b k).1] at e
    contradiction
  refine ⟨u,fun x a => (written s b u p e x a).1,?_⟩
  intro v a
  obtain ⟨_,x,d,g,l,_⟩ := decoded s b u p e v a
  exact ⟨x,d,l,g⟩


-- 两个可直接运行的见证变换。输入和输出均为普通列表。
def receive (n : Nat) (inputs : List Int) (flag : Bool) (v : Code) :=
  (Input.mapB Test.symbol v).bind (FromShort.readBits n inputs flag)

theorem received (n : Nat) (inputs : List Int) (flag : Bool) (v : Code) :
    (receive n inputs flag v).val=
      (FromShort.readBits n inputs flag (v.map Test.symbol)).val ∧
    (receive n inputs flag v).time=4*v.length+5*inputs.length+15 := by
  dsimp only [receive,Bill.bind]
  rw [(Input.map_ok _ _).1,(Input.map_ok _ _).2,FromShort.readTime,List.length_map]
  exact ⟨rfl,by omega⟩

theorem costed (e : (issue s b).val=some p) :
    ((issue s b).time≤charge p.n) ∧
    (∀ x,Satisfies s x →
      let z := send s b (answer s x)
      z.time≤sendCost p.n ∧
      ∃ v,z.val=some v ∧ (witness b p v).val=true ∧
        (receive p.n s.names b v).val=some (answer s x)) ∧
    (∀ v,(witness b p v).val=true →
      let z := receive p.n s.names b v
      z.time=4*v.length+5*s.names.length+15 ∧
      ∃ x,Satisfies s x ∧ z.val=some (answer s x) ∧
        (send s b (answer s x)).val=some v) := by
  obtain ⟨u,_,_⟩ := explicit s b p e
  have r := Option.some.inj (e.symm.trans (accepted s b u).1)
  refine ⟨?_,?_,?_⟩
  · rw [r]
    exact timed s b u
  · intro x a
    have k := written s b u p e x a
    refine ⟨send_time s u b p e x a,_,(sent s u b x a).1,k.1,?_⟩
    rw [(received _ _ _ _).1,decode_encode]
    exact k.2
  intro v a
  obtain ⟨_,x,d,k,w,_⟩ := decoded s b u p e v a
  exact ⟨(received _ _ _ _).2,_,d,((received _ _ _ _).1.trans k),
    (sent s u b x d).1.trans (congrArg some w)⟩

#print axioms costed
#print axioms answer_names
#print axioms answer_unique
#print axioms decoded
#print axioms written
#print axioms explicit
end MDBudget.Named
