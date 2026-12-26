-- 混合有边和孤立点的任意简单图中，反转点序不改变路径段数。
import LoopFormulaBatch
import LoopFirst
namespace LoopLock.Compare
open LoopLock.SumGraph LoopLock.Sharp Step

theorem gaps_comm (es : List Slot) (a b : Int) : gap es a b=gap es b a := by
  simp only [gap,adjacent,or_comm]

theorem pieces_pair (es : List Slot) (xs : List Int) (a b : Int) :
    pieces es (xs++[a,b])=pieces es (xs++[a])+gap es a b := by
  induction xs with
  | nil => simp only [List.nil_append,pieces,breaksFrom]; omega
  | cons i xs ih =>
    rw [List.cons_append,List.cons_append,pieces_cons,pieces_cons,ih]
    have r : rise es i (xs++[a,b])=rise es i (xs++[a]) := by cases xs <;> rfl
    rw [r]
    omega

theorem pieces_flip (es : List Slot) (xs : List Int) :
    pieces es xs.reverse=pieces es xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases xs with
    | nil => rfl
    | cons j xs =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
      change pieces es (xs.reverse++[j,i])=_
      rw [pieces_pair,gaps_comm es j i,←List.reverse_cons,ih,pieces_cons es i]
      change _=gap es i j+_
      omega

theorem pieces_snoc (es : List Slot) (xs : List Int) (i : Int) :
    pieces es (xs++[i])≤pieces es xs+1 := by
  rw [←pieces_flip,List.reverse_append]
  change pieces es (i::xs.reverse)≤_
  rw [pieces_cons,pieces_flip]
  have := rise_le es i xs.reverse
  omega

theorem pieces_extra (es : List Slot) (xs ys : List Int) :
    pieces es (xs++ys)≤pieces es xs+ys.length := by
  induction ys generalizing xs with
  | nil => simp
  | cons i ys ih =>
    have h := ih (xs++[i])
    rw [List.append_assoc] at h
    change pieces es (xs++i::ys)≤_ at h
    rw [List.length_cons]
    have := pieces_snoc es xs i
    omega

theorem order_flip_extra {vs xs ys : List Int} (ord : Order vs (xs++ys)) :
    Order vs (xs.reverse++ys) := by
  have d := distinct_cat.mp ord.diff
  exact order_comp ord (transfer (reverse_order d.1) (order_self d.2.1) ord.diff)

theorem pieces_bound {vs xs ys : List Int} {es : List Slot} (d : distinct vs)
    (ord : Order vs (xs++ys)) : pc vs es≤pieces es xs+ys.length :=
  Nat.le_trans (pc_le d es ord) (pieces_extra es xs ys)

theorem cheap_bridge {vs xs ys : List Int} {es : List Slot} (d : distinct vs)
    (ord : Order vs (xs++ys)) (tight : pieces es xs+ys.length≤pc vs es)
    {i : Int} {xs' : List Int} (last : xs=xs'++[i]) : GoodFirst vs es i := by
  have p := order_flip_extra ord
  have t := pieces_extra es xs.reverse ys
  rw [pieces_flip] at t
  have e := Nat.le_antisymm (Nat.le_trans t tight) (pc_le d _ p)
  rw [last,List.reverse_append] at p e
  exact ⟨_,p,e⟩

theorem terminal_cost {n c : Int} {w : Word} {d : Bool}
    (net : vy n c (w++[V c d])=0) : 2 ≤ cost n c (w++[V c d]) := by
  have z := vy_bound n c w
  cases d <;> simp [vy_append,vy,dy,unit,cost_append,cost,hit] at net ⊢ <;> omega

#print axioms cheap_bridge
end LoopLock.Compare
