-- SPDX-License-Identifier: MIT
import RunBridge
import SlideFinish
import HammingPhysical

/-!
任意目标空位的普通方盘有显式三次证书上界。
大盘直接把空格送到目标，再调用固定空格整理子程序。
-/
namespace Physical.Sync
open PuzzleLogic SlideCore.Finishing
variable {n k : Nat} {β p : Pos n} {A : Board n} {qs : List (Pos n)}

def cap (n : Nat) := 5984*n*(n*n+1)

theorem area_length (n r : Nat) : (area n r).length = n*r := by
  have width (i j : Nat) : (horizontal i j).length = j := by
    induction j with
    | zero => rfl
    | succ j ih => simp [horizontal,ih]
  induction r with
  | zero => simp [area]
  | succ r ih => rw [area,List.length_append,width,ih,Nat.mul_succ,Nat.add_comm]

theorem held {U : SlideCore.Board} {x : SlideCore.Cell} (large : 5 ≤ n)
    (r : SlideCore.Run n U id x x k) :
    SlideCore.Run n U id x x (rate n*(n*n)) := by
  have h := anchored large ⟨k,r⟩ (on_all (reached r).2.1)
  rw [area_length] at h
  exact h

theorem spare_rows (large : 5 ≤ n) (x y : SlideCore.Cell) :
    ∃ i : Nat, i < n ∧ x.1 ≠ i ∧ y.1 ≠ i := by
  by_cases a : x.1 = 0 ∨ y.1 = 0
  · by_cases b : x.1 = 1 ∨ y.1 = 1
    · exact ⟨2,by omega⟩
    exact ⟨1,by omega⟩
  exact ⟨0,by omega⟩


theorem run_bound {U : SlideCore.Board} {x y : SlideCore.Cell} (large : 5 ≤ n)
    (r : SlideCore.Run n U id x y k) :
    SlideCore.Run n U id x y (cap n) := by
  have rate_eq : 5984*n = rate n := by unfold rate; omega
  rw [cap,rate_eq,Nat.mul_succ,Nat.add_comm]
  by_cases same : x = y
  · subst y
    exact (held large r).weaken (Nat.le_add_left _ _)
  obtain ⟨i,hi,xx,yy⟩ := spare_rows large x y
  have u : SlideCore.inside n (i,0) := ⟨hi,by simp; omega⟩
  have v : SlideCore.inside n (i,1) := ⟨hi,by simp; omega⟩
  have jump := SlideCore.local_transport.1 U (whole large)
    (SlideCore.Finishing.here r.src) (SlideCore.Finishing.here r.dst)
    (SlideCore.Finishing.here u) (SlideCore.Finishing.here v) same
    (fun e => xx (congrArg Prod.fst e)) (fun e => xx (congrArg Prod.fst e))
    (fun e => yy (congrArg Prod.fst e)) (fun e => yy (congrArg Prod.fst e)) (by simp)
  exact jump.trans (held large (jump.reverse.trans r))

theorem first {B : Board n} {q : Pos n} (h : Walk β A p qs B q) : A p = β := by
  cases h with
  | stop hole => exact hole
  | step hole => exact hole

theorem short (large : 5 ≤ n) (h : Walk β A p qs id β) :
    ∃ ts, Walk β A p ts id β ∧ ts.length ≤ cap n := by
  have route := run h
  rw [extend_id] at route
  have result := run_bound large route
  rw [← extend_id n] at result
  exact recover result (first h)

theorem ordinary_cap (large : 5 ≤ n) (β : Pos n) : Cap (ordinary β) (cap n) := by
  rintro A ⟨qs,p,path⟩
  obtain ⟨ts,new,len⟩ := short large path
  exact ⟨ts,⟨p,new⟩,len⟩

theorem physical_cap (large : 5 ≤ n) (β : Pos n) : Cap (physical β) (cap n) := by
  rintro A ⟨qs,path⟩
  exact short large path

#print axioms ordinary_cap
#print axioms physical_cap

end Physical.Sync
