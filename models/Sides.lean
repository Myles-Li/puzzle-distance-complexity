/- SPDX-License-Identifier: MIT
   将空格放出、共同清道、整组停车与逐块逐轴实际费用接成一条路径。-/
import Release
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}


def bandPay (k : Int) (b : Nat) (x : Pos) : Nat :=
  if k-24*(b:Int)≤x.1 ∧ x.1≤k+4*(b:Int) then 10 else 0

def sideV (n k : Int) (b : Nat) (z x : Pos) :=
  (x.1-k).natAbs + 2*launchPay n b z x + bandPay k b x

structure Gates (k q lo : Int) (s : Board T) : Prop where
  lane : ∀ i, (s i).2 ≠ q
  gap : ∀ i, (s i).1 < lo-5 ∨ lo < (s i).1

variable {k q lo : Int} {xs : List T} {p : T → Int}

theorem entry (ok : Proper n t w) (row : ∀ i, (t i).1≠w.1)
    (gate : Gates k q lo t) (valid : 1≤q ∧ q≤n ∧ 7≤lo ∧ lo<k+2 ∧ k+2≤n) :
    ∃ d : Nat, (d:Int)≤2*n ∧ Path n t w t (lo-1,q) zero zero d := by
  have dim := ok.blank; unfold InBoard at dim
  obtain ⟨d,ld,p1⟩ := free_row (n:=n) (s:=t) w.1 w.2 q (by omega) (by
    intro c h; unfold between at h
    exact ⟨by unfold InBoard; dsimp; omega,fun i e => row i (show (t i).1=(w.1,c).1 from congrArg Prod.fst e)⟩)
  obtain ⟨e,le,p2⟩ := free_col (n:=n) (s:=t) q w.1 (lo-1) (by omega) (by
    intro r h; unfold between at h
    exact ⟨by unfold InBoard; dsimp; omega,fun i e => gate.lane i (congrArg Prod.snd e)⟩)
  exact ⟨_,by omega,liftClear (free_after p1 p2)⟩

theorem prepare (ok : Proper n t w) (row : ∀ i, (t i).1≠w.1)
    (gate : Gates k q lo t) (valid : 1≤q ∧ q≤n ∧ 7≤lo ∧ lo<k+2 ∧ k+2≤n)
    (cover : ∀ i, i∈xs) :
    ∃ d : Nat, (d:Int)≤2*n+5*(5*n*(xs.length:Int)+1) ∧
      Path n t w (raised lo (k+2) 5 t) (lo-6,q) (cost lo (k+2) 5 t) zero d ∧
      (∀ i, (raised lo (k+2) 5 t i).2≠q ∧
           3≤((raised lo (k+2) 5 t i).1-k).natAbs) := by
  obtain ⟨d,ld,start⟩ := entry ok row gate valid
  let cs := xs.map (fun i => (t i).2)
  have bound (c) (hc : c∈cs) : 1≤c ∧ c≤n ∧ c≠q := by
    obtain ⟨i,_,ei⟩ := List.mem_map.mp hc
    rw [←ei]
    exact ⟨(ok.labeled i).2.2.1,(ok.labeled i).2.2.2,gate.lane i⟩
  have cov (i) : (t i).2 ∈ cs := List.mem_map.mpr ⟨i,cover i,rfl⟩
  obtain ⟨e,le,path,_,clean⟩ := clear_band (s:=t) (lo:=lo) (hi:=k+2) 5
    (by omega) bound cov gate.gap (preserve start ok)
  have len : cs.length = xs.length := List.length_map _ _
  rw [len] at le
  have whole := before start (liftClear path)
  rw [show lo-1-((5:Nat):Int)=lo-6 by omega] at whole
  refine ⟨_,by omega,whole,?_⟩
  intro i; obtain ⟨_,lane,dist,_⟩ := clean i
  exact ⟨lane,by omega⟩

theorem side_budget (start : Path n s z t w v zero a)
    (pay : ∀ i, v i≤launchPay n b z (s i))
    (geo : 1≤b ∧ k-21*(b:Int)≤lo-5 ∧ lo≤k-4)
    (i : T) :
    v i + cost lo (k+2) 5 t i + toV (raised lo (k+2) 5 t) k i ≤
      sideV n k b z (s i) := by
  have fee := pay i
  have small : launchPay n b z (s i)≤1 := by unfold launchPay; split <;> split <;> omega
  have dist := (lower start i).1
  unfold sideV toV raised cost bandPay
  by_cases between' : lo<(t i).1 ∧ (t i).1≤k+2
  · have real : k-24*(b:Int)≤(s i).1 ∧ (s i).1≤k+4*(b:Int) := by omega
    rw [if_pos between',if_pos between',if_pos real]
    dsimp; omega
  · rw [if_neg between',if_neg between']
    split <;> omega

#print axioms prepare
#print axioms side_budget

variable [DecidableEq T]

theorem one_side (ok : Proper n s z) (start : Path n s z t w v zero a)
    (len : a≤b) (pay : ∀ i, v i≤launchPay n b z (s i))
    (row : ∀ i, (t i).1≠w.1) (col : ∀ i, (t i).2=(s i).2)
    (gate : Gates k q lo t) (spot : Spots n q p)
    (cover : ∀ i, i∈xs) (small : xs.length≤b)
    (geo : 1≤b ∧ k-21*(b:Int)≤lo-5 ∧ lo≤k-4)
    (valid : 1≤q ∧ q≤n ∧ 7≤lo ∧ lo<k+2 ∧ k+2≤n) :
    ∃ V : Cost T, ∃ d : Nat, (d:Int)≤100*n*(b:Int) ∧
       Path n s z (garage k p) (lo-6,q) V (toH s p) d ∧
       (∀ i, V i≤sideV n k b z (s i)) := by
  obtain ⟨d1,l1,p1,space⟩ := prepare (preserve start ok) row gate valid cover
  have rd : Ready k q (raised lo (k+2) 5 t) p xs := by
    refine ⟨fun i => (space i).1,?_,fun i _ => ⟨(space i).2,cover i⟩⟩
    intro i eq; have gap := (space i).2; omega
  obtain ⟨d2,l2,p2⟩ := many (preserve p1 (preserve start ok)) spot rd (by omega) b small
  have all := (start.join p1).join p2
  have he : plus (plus (zero : Cost T) zero) (toH (raised lo (k+2) 5 t) p) = toH s p := by
    funext i; simp [toH,plus,zero,raised_column,col]
  rw [he] at all
  refine ⟨_,_,?_,all,fun i => side_budget start pay geo i⟩
  have xn := Int.mul_le_mul_of_nonneg_left (show (xs.length:Int)≤(b:Int) by omega)
    (show 0≤n by omega)
  have nb := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤(b:Int) by omega)
    (show 0≤n by omega)
  have bn := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤n by omega)
    (show 0≤(b:Int) by omega)
  rw [Int.mul_one] at nb
  rw [Int.one_mul] at bn
  rw [Int.mul_assoc] at l1
  rw [Int.mul_assoc] at l2
  rw [Int.mul_assoc]
  omega

#print axioms one_side
end Parking
