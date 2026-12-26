-- SPDX-License-Identifier: MIT
-- 三阶小例不依赖计算机的外部搜索记录。此文件直接在通用滑步定义上验证上、下界。
import models.UnitCost
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace GuideFour
open SlideCore Freight SharedLine

def cells : List Cell := [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

theorem inside_iff (p : Cell) : p∈cells ↔ inside 3 p := by
  obtain ⟨i,j⟩ := p
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,inside]
  omega

def valid (p : Cell) := decide (p.1<3 ∧ p.2<3)

def off (B : Board) := ∀ p, ¬inside 3 p → B p=p

def test (A : Board) (p : Cell) : List Cell → Bool
  | [] => decide (p=corner 3) && cells.all (fun q => decide (A q=q))
  | q::qs => valid p && valid q && decide (dist p q=1) && test (swap p q A) q qs

theorem play {A : Board} {p : Cell} {qs : List Cell} (h : off A)
    (v : test A p qs=true) : Run 3 A id p (corner 3) qs.length := by
  induction qs generalizing A p with
  | nil =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    have b : A=id := by
      funext q
      by_cases e : inside 3 q
      · exact v.2 q ((inside_iff q).mpr e)
      exact h q e
    rw [b,v.1];exact .stop (by unfold inside;decide)
  | cons q qs ih =>
    simp only [test,valid,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨hp,hq⟩,adj⟩,u⟩ := v
    refine Run.step hp hq adj (ih ?_ u)
    intro z hz
    have x : z≠p := fun e => hz (e.symm ▸ (show inside 3 p from hp))
    have y : z≠q := fun e => hz (e.symm ▸ (show inside 3 q from hq))
    simp only [swap,exchange,if_neg x,if_neg y,h z hz]

def possible : Nat → Board → Cell → Bool
  | 0,A,p => decide (md 3 A p=0)
  | r+1,A,p => decide (md 3 A p=0) ||
      (decide (md 3 A p≤r+1) && cells.any (fun q =>
        decide (dist p q=1) && possible r (swap p q A) q))

theorem necessary {A : Board} {p : Cell} {r : Nat} (w : Run 3 A id p (corner 3) r) :
    possible r A p=true := by
  induction r generalizing A p with
  | zero =>
    have := md_lower w
    exact decide_eq_true (by omega : md 3 A p=0)
  | succ r ih =>
    have k := md_lower w
    rw [possible,Bool.or_eq_true]
    cases w with
    | stop =>
      left
      have a : md 3 id (corner 3)=0 := by simp [md,Whole,dist,zero_total]
      exact decide_eq_true a
    | @step _ _ _ q _ _ _ hq d tail =>
      right
      rw [Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
      exact ⟨k,q,(inside_iff _).mpr hq,by rw [Bool.and_eq_true];exact ⟨decide_eq_true d,ih tail⟩⟩

def table (digits : Nat) (p : Cell) :=
  if valid p then
    let i := 3*p.1+p.2
    let d := (digits/10^(8-i))%10
    Freight.square 3 (if d=0 then 8 else d-1)
  else p

theorem outside (digits : Nat) : off (table digits) := by
  intro p h
  unfold inside at h
  simp [table,valid,h]

def Exact (A : Board) (p : Cell) (k : Nat) :=
  A p=corner 3 ∧ Run 3 A id p (corner 3) k ∧
  ∀ r, Run 3 A id p (corner 3) r → k≤r

theorem both {digits k : Nat} {p : Cell} (qs : List Cell)
    (v : table digits p=corner 3 ∧ test (table digits) p qs=true ∧ qs.length=k)
    (u : possible (k-1) (table digits) p=false) : Exact (table digits) p k := by
  refine ⟨v.1, v.2.2 ▸ play (outside _) v.2.1, ?_⟩
  intro r wr
  by_cases h : k≤r
  · exact h
  have z := necessary (wr.weaken (show r≤k-1 by omega))
  rw [u] at z;contradiction

#print axioms both
end GuideFour
