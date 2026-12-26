-- SPDX-License-Identifier: MIT
import MDBCircuit
/-!
直接由变量在输入表中的位置找到对应的真实标记边。
不需要再计算网络的门号、布线或盘面逆映射。
-/
namespace MDBudget.Marker
open MDFlow.Bip.Source (n m Satisfies)
open MDFlow.Boolean MDJoin MDGrid DirectedTRVB
open MDBudget.PriorityBoard
set_option maxHeartbeats 2000000
set_option maxRecDepth 5400
set_option synthInstance.maxSize 5000
variable {I J : Type} [DecidableEq I] [DecidableEq J]

def tag (i : I) : MDFlow.Control I J := .inl (some (i,true))
def front (xs : List I) : List (MDFlow.Control I J) :=
  ((gather (fun i => [(i,false),(i,true)]) xs).map some).map Sum.inl

theorem front_pos (i : I) (xs : List I) (ys : List (MDFlow.Control I J)) (h : i∈xs) :
    pos (tag i) (front xs++ys)=2*pos i xs+1 := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    have eq : front (J:=J) (j::xs)=.inl (some (j,false))::tag j::front xs := by
      simp [front,gather,tag]
    rw [eq,List.cons_append,List.cons_append,pos]
    rw [if_neg (by simp [tag]),pos,pos]
    by_cases e : i=j
    · subst j
      simp
    have d : tag (J:=J) i≠tag j := by simp [tag,e]
    rw [if_neg d,if_neg e,ih ((List.mem_cons.mp h).resolve_left e)]
    omega

theorem offset (F : MDFlow.Triple I J) (i : I) :
    tapIndex (box F) (tag i)=2*pos i F.atoms.seq+2 := by
  let ys := (MDFlow.double F.schema.tests).seq.map
    (fun c => (Sum.inr c : MDFlow.Control I J))
  change pos (tag i) (.inl none::(front F.atoms.seq++ys))=_
  rw [pos,if_neg (by simp [tag]),front_pos i _ ys (F.atoms.every i)]

theorem prefix_slot (i : I) (xs : List I) (ys : List J) (h : i∈xs) :
    pos (Sum.inl i) (xs.map Sum.inl++ys.map Sum.inr)=pos i xs := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.map_cons,List.cons_append,pos,pos]
    by_cases e : i=j
    · subst j;simp
    rw [if_neg (by simp [e]),if_neg e,ih ((List.mem_cons.mp h).resolve_left e)]

theorem some_pos (i : I) (xs : List I) (h : i∈xs) :
    pos (some i) (xs.map some)=pos i xs := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.map_cons,pos,pos]
    by_cases e : i=j
    · subst j;simp
    rw [if_neg (by simp [e]),if_neg e,ih ((List.mem_cons.mp h).resolve_left e)]

theorem shifted (F : MDFlow.Triple I J) (i : I) :
    pos (Extra.x i) (Extra.add F).atoms.seq=pos i F.atoms.seq+1 := by
  let l := MDFlow.union F.atoms F.clauses
  change pos (some (Sum.inl i)) (none::l.seq.map some)=_
  rw [pos,if_neg (by simp),some_pos _ _ (l.every _)]
  exact congrArg Nat.succ (prefix_slot i _ F.clauses.seq (F.atoms.every i))

theorem initial (F : MDFlow.Triple I J) :
    pos (none : Extra.Var I J) (Extra.add F).atoms.seq=0 := by
  change pos none (none::(MDFlow.union F.atoms F.clauses).seq.map some)=0
  rw [pos,if_pos rfl]

#print axioms offset
#print axioms shifted
end MDBudget.Marker
