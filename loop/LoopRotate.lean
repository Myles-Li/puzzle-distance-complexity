-- 把孤立单子句接在其负文字端口后，切开其后的一条链边并循环交换两段。
import LoopCut
import LoopLinear
namespace LoopLock.Sharp
open LoopLock.Network LoopLock.Network.Pin
open LoopLock.SAT (Formula Node Truth Choice Raw RawSat Three)
open LoopLock.SAT.Node
open LoopLock.Sparse

theorem core_front (f : Formula) (w : Choice) (i k : Nat) :
    ∃ tail, body f w i (k+1) ++ [G i (k+1)] = piece f w i 0 ++ G i 1::tail := by
  induction k with
  | zero => exact ⟨[],rfl⟩
  | succ k ih =>
    obtain ⟨u,e⟩ := ih
    have p : piece f w i (k+1) = G i (k+1) :: pieceTail f w i (k+1) := by
      unfold piece pieceTail; split <;> rfl
    refine ⟨u++(pieceTail f w i (k+1)++[G i (k+2)]),?_⟩
    rw [body,p]
    have z : ∀ a b : List Node, ∀ x, a++x::b=(a++[x])++b := by
      intro a b x; rw [List.append_assoc]; rfl
    rw [z (body f w i (k+1)) _ _,e]
    simp only [List.append_assoc,List.cons_append]

theorem slack_site (cs : Raw) :
    site (protect cs) (slack cs) 0=2*cs.length ∧
    0<span (protect cs) (slack cs) := by
  have has : (protect cs).has (slack cs) (2*cs.length) false=true := by
    simp [protect,last_at]
  have t : touches (protect cs) (slack cs) (2*cs.length)=true := by
    rw [touches,has]; simp
  have s : sites (protect cs) (slack cs) =
      (2*cs.length)::((nums (2*cs.length)).filter (touches (protect cs) (slack cs))) := by
    rw [sites,show (protect cs).clauses=2*cs.length+1 by rfl,nums,List.filter_cons,if_pos t]
  rw [site,span,s]
  exact ⟨rfl,by simp⟩

theorem slack_piece (cs : Raw) :
    let i := slack cs
    piece (protect cs) (defaultW cs) i 0=[G i 0,A i 0,B i 0] := by
  have e : defaultW cs (2*cs.length) ≠ slack cs := by
    rw [defaultW,if_neg (by omega),if_neg (by omega)]
    omega
  dsimp only
  rw [piece,(slack_site cs).1,if_neg e]

theorem slack_arc (cs : Raw) :
    arc (protect cs) (B (slack cs) 0) (C (2*cs.length))=true := by
  simp only [arc,(slack_site cs).1]
  simp [protect,last_at]

def beforeCut (cs : Raw) : List Node :=
  let i := slack cs
  through (protect cs) (defaultX cs) (defaultW cs) i ++ [L i,G i 0,A i 0]

def afterCut (cs : Raw) : List Node :=
  let i := slack cs
  (core (protect cs) (defaultW cs) i).drop 4 ++ [U i,K (protect cs).vars]

def branchA (cs : Raw) := K 0::(beforeCut cs++[B (slack cs) 0])
def branchB (cs : Raw) := G (slack cs) 1::afterCut cs

theorem original_cut (cs : Raw) :
    ordered (protect cs) (defaultX cs) (defaultW cs) = branchA cs ++ branchB cs := by
  let i := slack cs
  let f := protect cs
  let w := defaultW cs
  have k : 0<span f i := (slack_site cs).2
  have cut : core f w i =
      G i 0::A i 0::B i 0::G i 1::(core f w i).drop 4 := by
    obtain ⟨u,e⟩ := core_front f w i (span f i-1)
    rw [show span f i-1+1=span f i by omega] at e
    change core f w i=piece f w i 0++G i 1::u at e
    have p : piece f w i 0=[G i 0,A i 0,B i 0] := slack_piece cs
    rw [p] at e
    rw [e]; rfl
  have d : defaultX cs i=true := by simp [defaultX,i]
  have sz : f.vars=i+1 := rfl
  change ordered f (defaultX cs) w =
    (K 0::((through f (defaultX cs) w i++[L i,G i 0,A i 0])++[B i 0])) ++
    (G i 1::((core f w i).drop 4++[U i,K f.vars]))
  rw [ordered,sz,through,row,if_pos d]
  have z : (L i::(core f w i++[U i])) =
      L i::G i 0::A i 0::B i 0::G i 1::((core f w i).drop 4++[U i]) := by
    exact congrArg (fun t => L i::(t++[U i])) cut
  rw [z]
  simp [List.append_assoc]

theorem rotated_enum (cs : Raw) :
    Enumeration (live (protect cs)) (branchB cs ++ (branchA cs ++ [C (2*cs.length)])) := by
  have e := enumeration cs
  rw [sequence,fallback,original_cut] at e
  exact rotate_enum e

#print axioms original_cut
#print axioms rotated_enum
end LoopLock.Sharp

namespace LoopLock.Sharp
open LoopLock.Network LoopLock.Network.Pin
open LoopLock.SAT (Raw)
open LoopLock.SAT.Node LoopLock.Sparse

def rotated (cs : Raw) : List Int :=
  labels (sequence cs) (branchB cs ++ (branchA cs ++ [C (2*cs.length)]))

theorem rotated_order (cs : Raw) : Order (labelsV cs) (rotated cs) :=
  labels_order (enumeration cs) (rotated_enum cs)

theorem rotated_two (cs : Raw) : pieces (graphE cs) (rotated cs)=2 := by
  have h := through_track (default_almost cs).good (Nat.le_refl _)
  have e := original_cut cs
  rw [ordered,branchA,branchB,List.cons_append,List.append_assoc] at e
  have q := List.cons.inj e
  rw [q.2] at h
  have split := split_track (xs:=beforeCut cs) (y:=B (slack cs) 0)
    (z:=G (slack cs) 1) (ys:=afterCut cs) h
  have joined := split.1.cat (Track.one (slack_arc cs))
  have sub := fun i m => ((enumeration cs).mem i).mpr (((rotated_enum cs).mem i).mp m)
  exact joined_two split.2 joined sub (by simp [arc])

def firstLabel (cs : Raw) : Int :=
  code (expand (sequence cs)) (I (G (slack cs) 1))
def lastLabel (cs : Raw) : Int :=
  code (expand (sequence cs)) (O (C (2*cs.length)))

def innerLabels (cs : Raw) : List Int :=
  let idx := code (expand (sequence cs))
  let a := G (slack cs) 1
  let z := C (2*cs.length)
  idx (M a)::idx (O a)::(labels (sequence cs) (afterCut cs++branchA cs)++[idx (I z),idx (M z)])

theorem rotated_labels (cs : Raw) :
    rotated cs=firstLabel cs::(innerLabels cs++[lastLabel cs]) := by
  rw [rotated,branchB,←List.append_assoc,List.cons_append]
  change _::_::_::labels (sequence cs) ((afterCut cs++branchA cs)++[C (2*cs.length)]) = _
  rw [labels_cat]
  simp only [innerLabels,List.cons_append,List.append_assoc]
  rfl

theorem first_non (cs : Raw) : NonEnd (labelsV cs) (graphE cs) (firstLabel cs) := by
  have m := (slack_site cs).2
  have a : live (protect cs) (G (slack cs) 1) :=
    ⟨by change slack cs<slack cs+1; omega,by omega⟩
  exact leaf_excludes (p:=I (G (slack cs) 1)) (enumeration cs)
      (network (protect cs)) a (by simp) (by simp)

theorem last_non (cs : Raw) : NonEnd (labelsV cs) (graphE cs) (lastLabel cs) :=
  leaf_excludes (p:=O (C (2*cs.length))) (enumeration cs) (network (protect cs))
    (default_almost cs).legal (by simp) (by simp [lastK])

#print axioms rotated_two
#print axioms first_non
#print axioms last_non
end LoopLock.Sharp
