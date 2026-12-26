/- SPDX-License-Identifier: MIT
   只需在终点给出几何与两轴不等式。把实钱包按相邻边倒推，得到整条严格路径。-/
import StrictBudget
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1600000

theorem raw_key {n b p g Z MS C Q M : Nat}
    (size : 1≤b ∧ 65536*b≤n ∧ 4096*p≤n)
    (over : Z≤4*p*n) (path : g+M≤MS+2*Z)
    (lb : 16*MS+n*n ≤ 16*C)
    (upper : Q ≤ M+580*n*b+4*b) :
    32*g+(32*Q+n*n)<32*C := by
  have eb := Nat.mul_le_mul_left n size.2.1
  have ep := Nat.mul_le_mul_right n size.2.2
  have low := Nat.mul_le_mul_right b (show 1≤n by omega)
  rw [←Nat.mul_assoc,Nat.mul_comm n 65536,Nat.mul_assoc] at eb
  rw [Nat.mul_assoc] at ep over
  rw [Nat.mul_assoc] at upper
  rw [Nat.one_mul] at low
  omega

variable {T : Type} [DecidableEq T]

-- 只对存在共同预算的盘要求估价上界，未定义最短路的盘不进入归纳。
theorem strict_from_budget {n b g scale C q factor : Nat} {start x y : Box T}
    {J : Bool → Box T → Nat} {heuristic : Box T → Nat}
    (support : Supports (Y:=View) (RealEdge n) project (rule n) J factor)
    (pos : 0<scale)
    (allowed : ∀ a l, Feasible (Y:=View) project (rule n) b J factor a y l → 32*heuristic a ≤ scale*(32*joint (Y:=View) project (rule n) b J factor a y+n*n))
    (run : Walk (RealEdge n) start g x)
    (feasible : Feasible (Y:=View) project (rule n) b J factor x y q)
    (key : 32*g+(32*q+n*n)<32*C) :
    Strict (RealEdge n) heuristic scale C start g x := by
  have turnKey {a : Box T} {d l : Nat}
      (ok : Feasible (Y:=View) project (rule n) b J factor a y l)
      (low : 32*d+(32*l+n*n)<32*C) : scale*d+heuristic a<scale*C := by
    have jq : joint (Y:=View) project (rule n) b J factor a y ≤ l := minimum_le ok
    have pay := Nat.le_trans (allowed a l ok) (Nat.mul_le_mul_left scale
       (show 32*joint (Y:=View) project (rule n) b J factor a y+n*n ≤ 32*l+n*n by omega))
    have paid := Nat.mul_lt_mul_of_pos_left low pos
    rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm scale 32,Nat.mul_assoc,
        ←Nat.mul_assoc scale 32 C,Nat.mul_comm scale 32,Nat.mul_assoc 32 scale C] at paid
    omega
  induction run generalizing q with
  | root => exact .root (by simpa using turnKey feasible key)
  | snoc _ e ih =>
    exact .snoc (ih (add_one support e feasible) (by omega)) e (turnKey feasible key)

theorem endpoint_key (n b : Nat) (k : Int) (start x y : Box T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (all : List T) (distinct : Distinct all) (full : ∀ i, i∈all)
    (size : all.length+1=n*n)
    (room : 1≤b ∧ 65536*(b:Int)≤n ∧ 2*k=n)
    (long : ∀ i, (n:Int) ≤ 32*(budgetH x y i:Int))
    (J : Bool → Box T → Nat) (factor : Nat)
    (JV : J true x ≤ factor*total (all.map (mdV x y)))
    (JH : J false x ≤ factor*total (all.map (mdH x y)))
    {p g Z scale MS C : Nat}
    (bands : 4096*p≤n) (over : Z≤4*p*n)
    (path : g+(total (all.map (baseV k x y))+total (all.map (mdH x y)))≤MS+2*Z)
    (lb : 16*MS+n*n ≤ 16*C) (pos : 0<scale)
    (heuristic : Box T → Nat)
    (allowed : ∀ a l, Feasible (Y:=View) project (rule n) b J factor a y l → 32*heuristic a ≤ scale*(32*joint (Y:=View) project (rule n) b J factor a y+n*n))
    (support : Supports (Y:=View) (RealEdge n) project (rule n) J factor)
    (run : Walk (RealEdge n) start g x) :
    Strict (RealEdge n) heuristic scale C start g x := by
  obtain ⟨len,sol⟩ := uniform_projection n b k x y left right all distinct full size room long
  have ok : AxisOK J factor x (purse n b k x y all) := by
    intro axis
    unfold purse
    rw [axis_cash]
    cases axis
    · exact JH
    · exact Nat.le_trans JV (Nat.mul_le_mul_left _
        (total_mono (mdV x y) (budgetV n k b x y) all (fun i _ => dominates_V n b k x y i)))
  have feasible : Feasible (Y:=View) project (rule n) b J factor x y
      (purse n b k x y all).length := ⟨_,rfl,fun P pl _ => sol P pl,ok⟩
  refine strict_from_budget support pos allowed run feasible ?_
  refine raw_key ⟨room.1,by omega,bands⟩ over path lb ?_
  rw [Int.mul_assoc] at len
  rw [Nat.mul_assoc]
  unfold mdH
  omega

#print axioms endpoint_key

-- 不能给每个编号各付 g 再求和。下式使用无重性把单步费用只付给唯一发生移动的编号。
theorem sum_shift (all : List T) (distinct : Distinct all) (i : T) (f g : T → Nat)
    (fixed : ∀ j, j≠i → f j=g j) (paid : f i≤g i+1) :
    total (all.map f) ≤ total (all.map g)+1 := by
  have same (xs : List T) (miss : i∉xs) : total (xs.map f)=total (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have neq : x≠i := by intro e; subst x; exact miss (by simp)
      have rest : i∉xs := fun h => miss (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.map_cons,total,total,fixed x neq,ih rest]
  induction all with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have dx : x∉xs ∧ Distinct xs := distinct
    rw [List.map_cons,List.map_cons,total,total]
    by_cases e : x=i
    · subst x; rw [same _ dx.1]; omega
    · rw [fixed _ e]; have := ih dx.2; omega

theorem edge_axes (n : Nat) (all : List T) (distinct : Distinct all)
    (start x y : Box T) (edge : RealEdge n start x) :
    total (all.map (mdV start y)) ≤ total (all.map (mdV x y))+1 ∧
    total (all.map (mdH start y)) ≤ total (all.map (mdH x y))+1 := by
  obtain ⟨ok,_,adj,swap,i,hit⟩ := edge
  have fixed (j : T) (ne : j≠i) : x.1 j=start.1 j := by
    have other : start.1 j≠x.2 := fun h => ne (ok.unique j i (h.trans hit.symm))
    rw [swap]; simp [scatter,other]
  have moved : x.1 i=start.2 := by rw [swap]; simp [scatter,hit]
  unfold Adj at adj
  constructor
  · apply sum_shift all distinct i
    · intro j ne; unfold mdV; rw [fixed _ ne]
    · unfold mdV; rw [moved,hit]; omega
  · apply sum_shift all distinct i
    · intro j ne; unfold mdH budgetH; rw [fixed _ ne]
    · unfold mdH budgetH; rw [moved,hit]; omega

theorem walk_axes (n : Nat) (all : List T) (distinct : Distinct all)
    (start x y : Box T) {g : Nat} (run : Walk (RealEdge n) start g x) :
    total (all.map (mdV start y)) ≤ total (all.map (mdV x y))+g ∧
    total (all.map (mdH start y)) ≤ total (all.map (mdH x y))+g := by
  induction run with
  | root => simp
  | snoc _ edge ih =>
    have step := edge_axes n all distinct _ _ y edge
    omega

theorem walk_proper (n : Nat) (start x : Box T) {g : Nat}
    (ok : Proper n start.1 start.2) (run : Walk (RealEdge n) start g x) :
    Proper n x.1 x.2 := by
  induction run with
  | root => exact ok
  | @snoc _ fromP toP _ e _ =>
    obtain ⟨valid,bounds,adj,swap,_⟩ := e
    rw [swap]
    exact preserve (Path.step bounds adj) valid

#print axioms walk_axes
#print axioms walk_proper

theorem edge_rev {n : Nat} {x y : Box T} (e : RealEdge n x y) : RealEdge n y x := by
  obtain ⟨ok,valid,adj,sw,i,hit⟩ := e
  refine ⟨?_,ok.blank,by unfold Adj at *; omega,?_,i,?_⟩
  · rw [sw]; exact preserve (Path.step valid adj) ok
  · rw [sw]; funext j
    by_cases eq : x.1 j=y.2 <;> simp [scatter,eq,ok.apart j]
  · rw [sw]; simp [scatter,hit]

theorem carried_axis (n factor : Nat) (J : Bool → Box T → Nat)
    (support : Supports (Y:=View) (RealEdge n) project (rule n) J factor)
    (start x : Box T) {g : Nat} (run : Walk (RealEdge n) start g x) (axis : Bool) :
    J axis x ≤ J axis start+factor*g := by
  induction run with
  | root => simp
  | snoc _ edge ih =>
    obtain ⟨a,_,pay⟩ := support _ _ (edge_rev edge)
    have localCap := pay axis
    rw [Nat.mul_succ]
    split at localCap <;> simp at localCap <;> omega

-- 在初盘上尚有 2g 步余量时，可以由初盘两轴的估计导出终盘所需的估计。
theorem axes_from_start (n : Nat) (all : List T) (distinct : Distinct all)
    (start x y : Box T) {g : Nat} (run : Walk (RealEdge n) start g x)
    (J : Bool → Box T → Nat) (factor : Nat)
    (support : Supports (Y:=View) (RealEdge n) project (rule n) J factor)
    (vert : J true start+2*(factor*g) ≤ factor*total (all.map (mdV start y)))
    (hor : J false start+2*(factor*g) ≤ factor*total (all.map (mdH start y))) :
    J true x ≤ factor*total (all.map (mdV x y)) ∧
    J false x ≤ factor*total (all.map (mdH x y)) := by
  have bound := walk_axes n all distinct start x y run
  have v := Nat.mul_le_mul_left factor bound.1
  have h := Nat.mul_le_mul_left factor bound.2
  rw [Nat.mul_add] at v h
  have tv := carried_axis n factor J support start x run true
  have th := carried_axis n factor J support start x run false
  omega

#print axioms axes_from_start
end Parking

