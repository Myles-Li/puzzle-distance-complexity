-- SPDX-License-Identifier: MIT
import MDBCheck
import MDTableArray
/-!
按行连续排列的 n² 个机器字。数字 0 表示空格。任意合法盘的逐号位置表
都能线性填入这个数组。每个真滑步只读一张牌并写两个格。
-/
namespace MDBudget.Raster
open MDVisit MDJoin ClearRows Belt.Reversed
set_option maxHeartbeats 1600000
variable {n : Nat} {p q : Cell} {X : Normal n} {a : Array Nat}

theorem offset_ok (h : InBoard n p) :
    offset n p < n*n ∧ ((offset n p / n : Nat) : Int)=p.1-1 ∧
      ((offset n p % n : Nat) : Int)=p.2-1 := by
  unfold InBoard at h
  have pos : 0<n := by omega
  have x : ((p.1-1).toNat:Int)=p.1-1 := Int.toNat_of_nonneg (by omega)
  have y : ((p.2-1).toNat:Int)=p.2-1 := Int.toNat_of_nonneg (by omega)
  have r : (p.1-1).toNat+1 ≤ n := by omega
  have c : (p.2-1).toNat < n := by omega
  have b := Nat.mul_le_mul_left n r
  rw [Nat.mul_succ] at b
  simp only [offset,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt c,
    Nat.mod_eq_of_lt c]
  omega

theorem index_inj (h : InBoard n p) (k : InBoard n q)
    (e : offset n p=offset n q) : p=q := by
  have x := (offset_ok h).2
  have y := (offset_ok k).2
  rw [e] at x
  apply Prod.ext <;> omega

theorem target_slot (n : Nat) (i : Number n) : offset n (cell n i)=i.val := by
  have d := Nat.div_add_mod i.val n
  simp only [offset,cell]
  have x : ((((i.val/n : Nat) : Int)+1)-1).toNat=i.val/n := by rw [Int.add_sub_cancel,Int.toNat_ofNat]
  have y : ((((i.val%n : Nat) : Int)+1)-1).toNat=i.val%n := by rw [Int.add_sub_cancel,Int.toNat_ofNat]
  rw [x,y,d]

structure Packed (n : Nat) (X : Normal n) (a : Array Nat) : Prop where
  extent : a.size=n*n
  blank : a.getD (offset n X.2) 0=0
  tile : ∀ i,a.getD (offset n (X.1 i)) 0=i.val+1

theorem put (dim : a.size=n*n) (h : InBoard n p) (g : InBoard n q) (v : Nat) :
    (a.setD (offset n p) v).getD (offset n q) 0 =
      if p=q then v else a.getD (offset n q) 0 := by
  rw [MDGrid.Tables.write_read _ _ _ _ _ (by rw [dim]; exact (offset_ok h).1)]
  by_cases f : p=q
  · rw [f,if_pos rfl,if_pos rfl]
  rw [if_neg (fun t => f (index_inj h g t)),if_neg f]

def fill (n : Nat) (a : Array Nat) : Rows.Rows n → Bill (Array Nat)
  | [] => ⟨a,1⟩
  | (i,p)::l =>
    let t := fill n (a.setD (offset n p) (i.val+1)) l
    ⟨t.val,t.time+1⟩

theorem fill_size (n : Nat) (a : Array Nat) (l : Rows.Rows n) :
    (fill n a l).val.size=a.size ∧ (fill n a l).time=l.length+1 := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons e l ih =>
    obtain ⟨i,t⟩ := e
    simp only [fill,(ih _).1,(ih _).2,List.length_cons,MDGrid.Tables.write_len,and_self]

theorem fill_read (full : Belt.Solid n X) (g : InBoard n q) (v : Nat)
    (l : List (Number n)) (a : Array Nat) (dim : a.size=n*n)
    (agree : ∀ i,X.1 i=q → i.val+1=v)
    (has : a.getD (offset n q) 0=v ∨ ∃ i,i∈l ∧ X.1 i=q) :
    (fill n a (Rows.rows n X l)).val.getD (offset n q) 0=v := by
  induction l generalizing a with
  | nil =>
    rcases has with t|⟨i,h,_⟩
    · exact t
    cases h
  | cons i l ih =>
    change (fill n a ((i,X.1 i)::Rows.rows n X l)).val.getD _ _=_
    rw [fill]
    dsimp only
    apply ih _ (by rw [MDGrid.Tables.write_len,dim])
    rw [put dim (full.1.labeled i) g]
    split
    · exact .inl (agree i (by assumption))
    rcases has with t|⟨j,m,e⟩
    · exact .inl t
    rcases List.mem_cons.mp m with rfl|m
    · contradiction
    exact .inr ⟨j,m,e⟩

def load (n : Nat) (a : Output.Sheet n) : Bill (Array Nat) :=
  let r := fill n (Array.mkArray (n*n) 0) a.1
  ⟨r.val,r.time+n*n+1⟩

theorem load_ok (full : Belt.Solid n X) :
    Packed n X (load n (Output.entries n X)).val ∧
    (load n (Output.entries n X)).time=n*n-1+1+n*n+1 := by
  let a := Array.mkArray (n*n) 0
  have dim : a.size=n*n := Array.size_mkArray _ _
  have f := fill_size n a (Rows.rows n X (Geo.labels n))
  constructor
  · refine ⟨f.1.trans dim,?_,?_⟩
    · exact fill_read full full.1.blank 0 (Geo.labels n) a dim
        (fun i e => False.elim (full.1.apart i e))
        (.inl (MDGrid.Tables.blank_read _ _ _))
    intro i
    exact fill_read full (full.1.labeled i) (i.val+1) (Geo.labels n) a dim
      (fun j e => congrArg (fun u : Number n => u.val+1) (full.1.unique j i e))
      (.inr ⟨i,Geo.complete_labels n i,rfl⟩)
  change (fill n a (Rows.rows n X (Geo.labels n))).time + n*n+1=_
  rw [f.2,Rows.rows,List.length_map,Geo.labels,Belt.index_size]

def slide (n : Nat) (a : Array Nat) (p q : Cell) :=
  (a.setD (offset n p) (a.getD (offset n q) 0)).setD (offset n q) 0

theorem slide_ok (full : Belt.Solid n X) (state : Packed n X a)
    (fit : InBoard n q) (ne : q≠X.2) :
    Packed n (Belt.next X q) (slide n a X.2 q) := by
  have h := full.1.blank
  have dim : (a.setD (offset n X.2) (a.getD (offset n q) 0)).size=n*n :=
    (MDGrid.Tables.write_len _ _ _).trans state.extent
  constructor
  · exact (MDGrid.Tables.write_len _ _ _).trans dim
  · change (slide n a X.2 q).getD (offset n q) 0=0
    rw [slide,put dim fit fit,if_pos rfl]
  intro i
  simp only [slide,Belt.next,scatter]
  split
  · rename_i e
    rw [put dim fit h,if_neg ne,put state.extent h h,if_pos rfl,←e]
    exact state.tile i
  rename_i e
  have g := full.1.labeled i
  rw [put dim fit g,if_neg (Ne.symm e),put state.extent h g,
    if_neg (Ne.symm (full.1.apart i))]
  exact state.tile i

#print axioms load_ok
#print axioms slide_ok


end MDBudget.Raster
