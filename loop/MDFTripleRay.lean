-- SPDX-License-Identifier: MIT
-- 每个边编号都和左端点一起复制。右端点仅由边编号各字段确定。
import MDFTripleSlots
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source DirectedTRVB
variable {A B K I J : Type}

theorem labelled_ok (x : Bill (List B)) (y : Bill (List K))
    (a : Enum A) (b : Enum K) (f : A → B)
    (u : x.val=a.seq.map f) (v : y.val=b.seq) :
    (prodP x y).val=(pairs a b).seq.map (fun p => (f p.1,p.2)) ∧
    (prodP x y).time≤x.time+y.time+prodCost a.seq.length b.seq.length := by
  obtain ⟨p,q⟩ := prodP_ok x y
  rw [u,v,cross_map] at p
  rw [u,v,List.length_map] at q
  exact ⟨p,q⟩

abbrev Aux (I J : Type) (d : Nat) := Sum (Token I) (Slot I J × Fin (d+1))
abbrev Marked (I J : Type) (d : Nat) := Aux I J d × Token I

def headRay {d : Nat} (i : Token I) : Marked I J d := (.inl i,i)
def tailRay {d : Nat} (p : Stamped I J × Fin (d+1)) : Marked I J d :=
  (.inr (p.1.1,p.2),p.1.2)
def tagged (F : Triple I J) (r : Ray F) := (r,first F r)

def raysB (f : Formula I J) : Bill (List (Marked I J f.atoms.length)) :=
  catP (mapP headRay (tokenB f))
       (mapP tailRay (prodP (slotsB f) (copies f false)))

def rayLen (d m : Nat) := 2*d+(d+1)*(2*d+3*m)
def rayCost (d m : Nat) :=
   9*d+5+(11*d+6*m+8+rangeCost d (d+1)+prodCost (2*d+3*m) (d+1)+
     2*((d+1)*(2*d+3*m))+2)+2*d+2

theorem ray_len (F : Triple I J) : (rays F).seq.length=rayLen (n F) (m F) := by
  rw [rays,union_size,token_len,pairs_len,finite_size,slot_len,rayLen]

theorem rays_ok (F : Triple I J) :
    (raysB (encode F)).val=(rays F).seq.map (tagged F) ∧
    (raysB (encode F)).time≤rayCost (n F) (m F) := by
  obtain ⟨a,b⟩ := token_ok F
  obtain ⟨u,y⟩ := slots_ok F
  obtain ⟨x,z⟩ := inner F
  obtain ⟨p,q⟩ := labelled_ok _ _ _ _ _ u x
  rw [slot_len,finite_size,z] at q
  rw [raysB,(catP_ok _ _).1,(catP_ok _ _).2]
  simp only [(mapP_ok _ _).1,(mapP_ok _ _).2,a,p,List.length_map,token_len,
    pairs_len,finite_size,slot_len,rayCost]
  refine ⟨?_,by omega⟩
  change _=(((tokens F).seq.map Sum.inl)++
    (pairs (slots F) (finite (n F+1))).seq.map Sum.inr).map (tagged F)
  simp only [List.map_append,List.map_map]
  rfl

#print axioms rays_ok
end MDBudget.FromTriple
