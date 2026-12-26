-- SPDX-License-Identifier: MIT
-- 双表里的任意整数线号在正边长上可换成标准线号，步数和每一格的轨迹不变。
import TableReach
namespace LoopLock.Audit
open Step Choice Tables

def canonicalStep (n : Int) : Step → Step
  | .H i d => .H (i%n) d
  | .V i d => .V (i%n) d

theorem canonical_run (n : Int) (p : Cell) (w : Word) :
    run n p (w.map (canonicalStep n))=run n p w := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.map_cons,run,run,ih]
    have u : act n (canonicalStep n s) p=act n s p := by
      cases s <;> simp [canonicalStep,act,Int.emod_emod]
    rw [u]

theorem valid_index {n : Int} (pos : 0<n) (i : Int) :
    0≤i%n ∧ i%n<n :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩

theorem canonical_legal {n : Int} (pos : 0<n) (w : Word) :
    Legal n (w.map (canonicalStep n)) := by
  constructor
  · intro i b h
    obtain ⟨s,_,e⟩ := List.mem_map.mp h
    cases s with
    | H j d => cases e; exact valid_index pos _
    | V _ _ => cases e
  intro j b h
  obtain ⟨s,_,e⟩ := List.mem_map.mp h
  cases s with
  | H _ _ => cases e
  | V _ _ => cases e; exact valid_index pos _

theorem normalize {n : Int} (pos : 0<n) {P : Board} {w : Word}
    (r : Reaches n P w) :
    ∃ v, Legal n v ∧ Reaches n P v ∧ v.length=w.length := by
  refine ⟨_,canonical_legal pos w,?_,List.length_map _ _⟩
  intro p hp
  rw [canonical_run]
  exact r _ hp

-- 前向从目标到牌位置图，反向从现格出发把每个牌送回其名字，两个约定逐步互逆。
theorem possible_iff {n : Int} (pos : 0<n) (A : Board) :
    Odd.Possible n A ↔ ∃ w, Legal n w ∧ Reaches n A w := by
  constructor
  · rintro ⟨P,w,p,t,r⟩
    obtain ⟨v,a,b,_⟩ := normalize pos r
    exact ⟨_,a.undo_legal,(run_iff p t _).mpr b.solve⟩
  rintro ⟨w,_,r⟩
  have p := r.perm pos
  have t := tableOf_ok p
  have rev := t.reverse p
  exact ⟨_,_,t.1,rev,((run_iff t.1 rev w).mp r).reach t.1⟩

theorem arbitrary_iff {n k : Int} (pos : 0<n) (A : Board) :
    Within n A k ↔ ∃ w, Reaches n A w ∧ (w.length : Int)≤k := by
  refine ⟨fun ⟨_,_,r,t⟩ => ⟨_,r,t⟩,?_⟩
  rintro ⟨w,r,t⟩
  obtain ⟨v,h,g,e⟩ := normalize pos r
  exact ⟨v,h,g,by rw [e]; exact t⟩

end LoopLock.Audit
#print axioms LoopLock.Audit.canonical_run
#print axioms LoopLock.Audit.canonical_legal
#print axioms LoopLock.Audit.possible_iff
#print axioms LoopLock.Audit.arbitrary_iff
