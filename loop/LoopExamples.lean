-- 数值例。仅求显式规模和小盘操作，不运行最短路搜索。
import LoopCountPacked
namespace LoopLock.Paper
open LoopLock.Sparse LoopLock.Sharp
open LoopLock.SAT (Raw)
open Step

def x : Raw := [[(3,true),(7,false)],[(7,true)]]
def y : Raw := [[(-42,true)],[(-42,false)]]
def cases4 : List Raw := [[],[[]],x,y]

#eval cases4.map mSize
#eval cases4.map sideN
#eval cases4.map cutoff
#eval cases4.map strongN
#eval cases4.map strongK

def small := graphWord 13 [0,1] [(0,1)] 2 [0,1]
def tinyBoard := graphBoard 13 [0,1] [(0,1)] 2

def stepLabel : Step → String
  | H i d => "H" ++ toString i ++ if d then "+" else "-"
  | V i d => "V" ++ toString i ++ if d then "+" else "-"

#eval small.map stepLabel
#eval [(12,0),(12,1),(0,12)].map tinyBoard

def tinyQuery : Query.Tree Bool := .ask [[]] (.leaf false) (.leaf true)
#eval Query.outputs tinyQuery
#eval (Query.testA tinyQuery id).map List.length
#eval (Query.testB tinyQuery id).map List.length

end LoopLock.Paper

namespace LoopLock.Paper
open LoopLock.Normal LoopLock.Counting LoopLock.Sharp

theorem tiny_graph : Graph [0,1] [(0,1)] 2 := by
  refine ⟨by decide,by simp [distinct],?_,by simp [noRepeat,adjacent],?_⟩
  · intro s t
    simp at t
    subst s
    simp
  · intro i m
    simp at m
    rcases m with rfl|rfl <;> simp [degree,isum,bit]

theorem tiny_private : Private [0,1] [(0,1)] 2 := by
  intro i m
  apply private_mem m
  simp at m
  rcases m with rfl|rfl <;> simp [degree,isum,bit]

theorem tiny_orders (pi : List Int) :
    HamiltonOrder [0,1] [(0,1)] pi ↔ pi=[0,1] ∨ pi=[1,0] := by
  constructor
  · intro h
    have s := h.1.len tiny_graph.points
    cases pi with
    | nil => contradiction
    | cons a tail =>
      cases tail with
      | nil => simp at s
      | cons b t =>
        simp at s
        have e := List.eq_nil_of_length_eq_zero s
        subst t
        have u := (h.1.members a).mp (List.mem_cons_self _ _)
        have v := (h.1.members b).mp (List.mem_cons.mpr (Or.inr (List.mem_cons_self _ _)))
        have d := h.1.diff.1
        simp at u v d
        rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp_all
  · rintro (rfl|rfl)
    · exact ⟨order_self tiny_graph.points,by simp [path,chain,adjacent]⟩
    · refine ⟨⟨by simp [distinct],?_⟩,by simp [path,chain,adjacent]⟩
      intro i; simp [or_comm]

theorem tiny_card : Counts (Optimal 13 tinyBoard) 64 := by
  have two := (Counts.single ([0,1] : List Int)).add (Counts.single [1,0]) (by simp)
  have h := two.replace (fun pi => (tiny_orders pi).symm)
  have pc_eq := (pc_hamilton (es:=[(0,1)]) tiny_graph.points (by decide)).mpr
    ⟨[0,1],(tiny_orders _).mpr (Or.inl rfl)⟩
  have b : Counts (Best [0,1] [(0,1)]) 2 := by
    apply h.replace
    intro pi
    simp only [Best,HamiltonOrder,pc_eq,pieces_one]
  have z := solution_count (n:=13) tiny_graph (by decide) (by decide) tiny_private b
  rw [pc_eq] at z
  exact z

#print axioms tiny_card
end LoopLock.Paper
