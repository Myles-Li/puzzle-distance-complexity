-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import RosterRun
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

variable {i z : Number n} {g : GroupD n} {E W : List (Number n)} {d s : Bool}
open OptimalSearch

-- 所有表共享一串费用凭据。对某张表，匿名费用可全由一张它不跟踪的牌代付。
def tolls (g : GroupD n) (l : List (Wind.Real n)) :=
  OptimalSearch.cost g.price (l.map (erase g.pattern))

def cards (d s : Bool) (h : Nat) : List (Number n) → List (Wind.Real n)
  | [] => []
  | i::t => copies ((i,d),s) h ++ cards d s h t

def spare (z : Number n) (t : Nat) : List (Wind.Real n) :=
  cards false true t [z] ++ cards false false t [z] ++
  cards true true t [z] ++ cards true false t [z]

def vouchers (z : Number n) (E W : List (Number n)) :=
  spare z (8*n) ++ cards false true (n-1) E ++ cards false false 1 W

theorem size (d s : Bool) (h : Nat) (E : List (Number n)) :
    (cards d s h E).length=E.length*h := by
  induction E with
  | nil => simp [cards]
  | cons _ E ih => simp [cards,length_copies,ih,Nat.add_comm,Nat.add_mul,Nat.succ_mul]

theorem available (z : Number n) (E W : List (Number n)) :
    (vouchers z E W).length=32*n+E.length*(n-1)+W.length := by
  simp only [vouchers,spare,List.length_append,size,List.length_cons,List.length_nil]
  simp
  omega

theorem add (g : GroupD n) (u v : List (Wind.Real n)) :
    tolls g (u++v)=tolls g u+tolls g v := by
  simp only [tolls,OptimalSearch.cost,List.map_append,Drift.join]

theorem regular (g : GroupD n) (d s : Bool) (h : Nat) (i : Number n) :
    tolls g (copies ((i,d),s) h)=h * Wind.rate g ((i,d),s) := by
  induction h with
  | zero => simp [tolls,copies,OptimalSearch.cost,total]
  | succ h ih =>
    rw [copies]
    change Wind.rate g ((i,d),s) + tolls g (copies ((i,d),s) h)=_
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem anonymous (off : z∉g.pattern) (t : Nat) :
    tolls g (spare z t)=t*bag g.price := by
  have one (a b) : tolls g (cards a b t [z])=t*g.price ((none,a),b) := by
    simp only [cards,List.append_nil,regular]
    simp [Wind.rate,erase,forget,off]
  simp only [spare,add,one,bag,priceX,priceY,Nat.mul_add]

theorem available_one (inside : i∈g.pattern) (mem : i∈E) (h : Nat) (d s : Bool) :
    h*g.price ((some i,d),s)≤tolls g (cards d s h E) := by
  induction E with
  | nil => contradiction
  | cons j E ih =>
    rw [cards,add,regular]
    rcases List.mem_cons.mp mem with eq|has
    · subst j
      simp [Wind.rate,erase,forget,inside];omega
    exact Nat.le_trans (ih has) (Nat.le_add_left _ _)

theorem none_zero (pat : g.pattern=[]) :
    lookup (board n k) g≤0 := by
  have eq : project ([] : List (Number n)) (board n k)=project [] (rowGoal n) := by
    refine Prod.ext ?_ rfl
    funext i
    have empty := i.property
    simp at empty
  unfold lookup
  refine minimum_le ⟨[],?_,rfl⟩
  rw [pat,eq]
  exact .root

theorem covered (fit : k<n) (ends : Ends k E) (width : g.pattern.length≤1)
    (sub : ∀ i,i∈g.pattern → i∈E++W) (off : z∉g.pattern) :
    lookup (board n k) g≤tolls g (vouchers z E W) := by
  rw [vouchers,add,add,anonymous off]
  cases pat : g.pattern with
  | nil => exact Nat.le_trans (none_zero pat) (Nat.zero_le _)
  | cons i rest =>
    have tail : rest=[] := by
      rw [pat,List.length_cons] at width
      cases rest with
      | nil => rfl
      | cons _ _ => simp at width
    subst rest
    have kept : i∈g.pattern := by simp [pat]
    by_cases old : i∈E
    · have under := right ends fit pat old
      have fund := available_one kept old (n-1) false true
      omega
    have fresh := ((Drift.together _ _ _).mp (sub i kept)).resolve_left old
    have under := left ends fit pat old
    have fund := available_one kept fresh 1 false false
    omega

#print axioms available
#print axioms anonymous
#print axioms covered
end Geo.Roster
