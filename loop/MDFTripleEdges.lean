-- SPDX-License-Identifier: MIT
-- 生成实际边表并证明与图定义的每条边及其顺序完全一致。
import MDFTripleRay
namespace MDBudget.FromTriple
open MDFlow MDFlow.Bip MDFlow.Bip.Source
variable {I J : Type} {d : Nat}

abbrev Tail (I J : Type) (d : Nat) := Sum (Token I) (Group I J × Fin (d+1))
abbrev R (I J : Type) (d : Nat) := Tail I J d × Fin (2*d+1)
abbrev E (I J : Type) (d : Nat) := Aux I J d × Fin (2*d+1)

def terminal : Aux I J d → Tail I J d
  | .inl i => .inl i
  | .inr (p,k) => .inr (name p,k)

def bundleLine (p : Marked I J d × Fin (2*d+1)) :
    Bipartite.Line (Token I) (R I J d) (E I J d) :=
  ((p.1.1,p.2),p.1.2,(terminal p.1.1,p.2))

def linesB (f : Formula I J) := mapP bundleLine (prodP (raysB f) (copies f true))

def lineCost (d m : Nat) := rayCost d m+rangeCost d (2*d+1)+
    prodCost (rayLen d m) (2*d+1)+2*((2*d+1)*rayLen d m)+2

theorem terminal_ok (F : Triple I J) (p : Ray F) :
    terminal p=second F p := by
  rcases p with _|⟨_,_⟩ <;> rfl

theorem line_ok (F : Triple I J) (p : Edge F) :
    bundleLine (tagged F p.1,p.2)=Bipartite.line (graph F) p := by
  dsimp only [bundleLine,tagged]
  rw [terminal_ok F]
  rfl

theorem lines_ok (F : Triple I J) :
    (linesB (encode F)).val=(Bipartite.encode (graph F)).edges ∧
    (linesB (encode F)).time≤lineCost (n F) (m F) := by
  obtain ⟨a,b⟩ := rays_ok F
  obtain ⟨x,y⟩ := outer F
  obtain ⟨p,q⟩ := labelled_ok _ _ _ _ _ a x
  rw [ray_len,finite_size,y,δ] at q
  rw [linesB,(mapP_ok _ _).1,(mapP_ok _ _).2,p,List.length_map,pairs_len,ray_len,
    finite_size,lineCost]
  refine ⟨?_,by unfold δ;omega⟩
  rw [List.map_map]
  exact congrArg (fun f => (pairs (rays F) (finite (δ F))).seq.map f)
    (funext fun i => line_ok F i)

def graphB (f : Formula I J) : Bill (Bipartite.GraphData (Token I)
    (R I J f.atoms.length) (E I J f.atoms.length)) :=
  let a := tokenB f
  let b := rightB f
  let c := linesB f
  ⟨⟨a.val,b.val,c.val⟩,a.time+b.time+c.time+1⟩

def graphCost (d m : Nat) := 5*d+3+rightCost d m+lineCost d m+1

theorem graph_ok (F : Triple I J) :
    (graphB (encode F)).val=Bipartite.encode (graph F) ∧
    (graphB (encode F)).time≤graphCost (n F) (m F) := by
  obtain ⟨a,b⟩ := token_ok F
  obtain ⟨p,q⟩ := right_ok F
  obtain ⟨x,y⟩ := lines_ok F
  dsimp only [graphB,graphCost]
  rw [a,p,x]
  exact ⟨rfl,by omega⟩

#print axioms graph_ok
end MDBudget.FromTriple
