-- SPDX-License-Identifier: MIT
import MDWeight
/-!
若输入还须声明正确的最优长度，把其余各行的所有合法解都判为未过边。
不需要另行求最短长度。空行、全空盘和平票均保留原约定。
-/
namespace MDBudget.Weighted
open Digits

def seen : List Tally → Option Nat
  | [] => none
  | z::zs => if z.1+z.2=0 then (seen zs).map Nat.succ else some 0

def exclude : Row → Row
  | [] => []
  | none::xs => none::exclude xs
  | some _::xs => some false::exclude xs

theorem sizes (r : Row) :
    (exclude r).length=r.length ∧ tally (exclude r)=(0,(tally r).1+(tally r).2) := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rcases x with _|(_|_) <;>
      simp only [exclude,tally,List.length_cons,ih.1,ih.2,Prod.mk.injEq,true_and,and_true] <;>
      first | trivial | omega

def focus : Nat → Table → Table
  | _,[] => []
  | 0,r::rs => r::rs.map exclude
  | k+1,r::rs => exclude r::focus k rs

theorem missed (a : Table) : ¬first ((a.map exclude).map tally) := by
  induction a with
  | nil => simp [first]
  | cons r rs ih =>
    rw [List.map_cons,List.map_cons,first,(sizes r).2]
    split
    · exact ih
    exact Nat.not_lt_zero _

theorem precise (a : Table) (k : Nat) :
    first ((focus k a).map tally) ↔ first (a.map tally) ∧ seen (a.map tally)=some k := by
  induction a generalizing k with
  | nil => simp [first,focus]
  | cons r rs ih =>
    rw [List.map_cons,first,seen]
    have p := missed rs
    rw [List.map_map] at p
    cases k with
    | zero =>
      rw [focus,List.map_cons,first]
      by_cases u : (tally r).1+(tally r).2=0
      · rw [if_pos u,if_pos u,if_pos u]
        cases seen (rs.map tally) <;> simp [p]
      rw [if_neg u,if_neg u,if_neg u]
      simp
    | succ k =>
      rw [focus,List.map_cons,first,(sizes r).2,Nat.zero_add]
      by_cases u : (tally r).1+(tally r).2=0
      · rw [if_pos u,if_pos u,if_pos u,ih]
        cases seen (rs.map tally) <;> simp
      rw [if_neg u,if_neg u,if_neg u]
      simp

theorem same_table (a : Table) (k : Nat) (m : Nat) (u : ∀ r,r∈a → r.length=m) :
    (focus k a).length=a.length ∧ ∀ r,r∈focus k a → r.length=m := by
  induction a generalizing k with
  | nil => simp [focus]
  | cons r rs ih =>
    have front := u r (List.mem_cons_self _ _)
    have rest : ∀ z,z∈rs → z.length=m := fun z p => u z (List.mem_cons_of_mem _ p)
    cases k with
    | zero =>
      rw [focus,List.length_cons,List.length_cons,List.length_map]
      refine ⟨rfl,?_⟩
      intro z p
      rcases List.mem_cons.mp p with rfl|e
      · exact front
      obtain ⟨s,w,rfl⟩ := List.mem_map.mp e
      exact (sizes s).1.trans (rest _ w)
    | succ k =>
      have b := ih k rest
      rw [focus,List.length_cons,List.length_cons,b.1]
      refine ⟨rfl,?_⟩
      intro z p
      rcases List.mem_cons.mp p with rfl|e
      · exact (sizes r).1.trans front
      exact b.2 _ e

theorem claimed (L k : Nat) (a : Table) (s : a.length=L+1)
    (t : ∀ xs,xs∈a → xs.length=4^L) :
    side L<count L (focus k a) ↔ first (a.map tally) ∧ seen (a.map tally)=some k := by
  have u := same_table a k _ t
  rw [fair L _ (u.1.trans s) u.2,precise]

#print axioms precise
#print axioms claimed
end MDBudget.Weighted
