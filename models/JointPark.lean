/- SPDX-License-Identifier: MIT
   两端到达同一停车格阵。层、列的选择只依赖当前模式，实际计费由全体模式共用。-/
import Sides
import PathBudget
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem mem_pair (l r : List T) (i : T) : i∈l++r ↔ i∈l ∨ i∈r := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append,List.mem_cons,ih]
    constructor
    · rintro (a|b|c)
      · exact Or.inl (Or.inl a)
      · exact Or.inl (Or.inr b)
      · exact Or.inr c
    · rintro ((a|b)|c)
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr c)

variable {k : Int} {xs : List T}
theorem open_pair (cover : ∀ i, i∈xs) (small : xs.length≤b)
    (room : 1≤b ∧ 2*(b:Int)<n) (s t : Board T) (k : Int) :
    ∃ q lo : Int, (1≤q ∧ q≤n) ∧ (1≤b ∧ k-21*(b:Int)≤lo-5 ∧ lo≤k-4) ∧
      Gates k q lo s ∧ Gates k q lo t := by
  obtain ⟨q,a,left,right,top,bot,out⟩ :=
    choose_corridors (n:=n) k b ((xs.map s)++(xs.map t))
      (by simp only [List.length_append,List.length_map]; omega)
  have ls (i : T) := out (s i) ((mem_pair _ _ _).mpr (Or.inl (List.mem_map.mpr ⟨i,cover i,rfl⟩)))
  have lt (i : T) := out (t i) ((mem_pair _ _ _).mpr (Or.inr (List.mem_map.mpr ⟨i,cover i,rfl⟩)))
  exact ⟨q,a-1,⟨left,right⟩,by omega,
    ⟨fun i => (ls i).1,fun i => by have := (ls i).2; omega⟩,
    ⟨fun i => (lt i).1,fun i => by have := (lt i).2; omega⟩⟩

def budgetV (n k : Int) (b : Nat) (x y : Box T) : Cost T :=
  fun i => sideV n k b x.2 (x.1 i)+sideV n k b y.2 (y.1 i)
def budgetH (x y : Box T) : Cost T :=
  fun i => ((x.1 i).2-(y.1 i).2).natAbs

variable [DecidableEq T]

theorem join_sides (left : Proper n s z) (right : Proper n t w)
    (cover : ∀ i, i∈xs) (small : xs.length≤b)
    (room : 1≤b ∧ 21*(b:Int)+2≤k ∧ k+2≤n)
    (wide : ∀ i, 2*(b:Int)+3 ≤ (((s i).2-(t i).2).natAbs:Int)) :
    ∃ V : Cost T, ∃ d : Nat, (d:Int)≤200*n*(b:Int) ∧
      Path n s z t w V (budgetH (s,z) (t,w)) d ∧
      ∀ i, V i ≤ budgetV n k b (s,z) (t,w) i := by
  obtain ⟨s',z',v,d,ld,rs,row,col,fee⟩ := release left xs cover small (by omega)
  obtain ⟨t',w',g,e,le,rt,row',col',fee'⟩ := release right xs cover small (by omega)
  obtain ⟨q,lo,bq,geo,gs,gt⟩ := open_pair (n:=n) cover small (by omega) s' t' k
  obtain ⟨p,spot,inside⟩ := assign xs cover q left right (fun i => by have := wide i; omega)
  have valid : 1≤q ∧ q≤n ∧ 7≤lo ∧ lo<k+2 ∧ k+2≤n := by omega
  obtain ⟨V,d1,bd,p1,f1⟩ := one_side left rs ld fee row col gs spot cover small geo valid
  obtain ⟨W,d2,be,p2,f2⟩ := one_side right rt le fee' row' col' gt spot cover small geo valid
  have complete := p1.join (p2.rev right)
  have exactH : plus (toH s p) (toH t p)=budgetH (s,z) (t,w) := by
    funext i; have bet := inside i
    unfold between at bet
    simp only [budgetH,plus,toH]; omega
  rw [exactH] at complete
  refine ⟨_,_,?_,complete,fun i => Nat.add_le_add (f1 i) (f2 i)⟩
  rw [Int.mul_assoc] at bd be ⊢
  omega

#print axioms join_sides

-- 供实际启发模型调用。输入两个完整位置表和一个共同数字清单。
-- 不以“存在逐块最优路线”为前提，输出每张投影的逐格带收费标签路线。
theorem joint_cash (n b : Nat) (k : Int) (x y : Box T)
    (left : Proper n x.1 x.2) (right : Proper n y.1 y.2)
    (all : List T) (distinct : Distinct all) (full : ∀ i, i∈all)
    (scale : 1≤b ∧ 65536*(b:Int)≤n ∧ 2*k=n)
    (long : ∀ i, (n:Int) ≤ 32*(budgetH x y i:Int))
    (spare : ∀ P : List T, P.length≤b → ∀ axis : Bool,
      200*(n:Int)*(b:Int) ≤ (total ((all.filter (fun i => decide (i∉P))).map
      (if axis then budgetV n k b x y else budgetH x y)):Int)) :
    ∀ P : List T, P.length ≤ b →
      ∃ l, Charged (rule n P) (project P x) l (project P y) ∧
         Fits P (cash (budgetV n k b x y) (budgetH x y) all) l := by
  intro P small
  obtain ⟨xs,len,cover⟩ := enum P
  have wide (i : Sub P) : 2*(b:Int)+3 ≤
      ((((project P x).1 i).2-((project P y).1 i).2).natAbs:Int) := by
    have L := long i.val
    simp only [project,budgetH] at L ⊢
    omega
  obtain ⟨V,d,ld,path,f⟩ := join_sides (restrict left P) (restrict right P) cover
      (show xs.length≤b by omega) (k:=k) (by omega) wide
  exact chargedFits path (restrict left P) all distinct full
      (budgetV n k b x y) (budgetH x y) (fun i => ⟨f i,Nat.le_refl _⟩)
      (fun axis => by have := spare P small axis; omega)

#print axioms joint_cash
end Parking
