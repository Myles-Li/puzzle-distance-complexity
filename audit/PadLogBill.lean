-- SPDX-License-Identifier: MIT
-- 每个坏副本必须指向一张邻近的上升牌，几何分离使同一牌不能同时支付两份。
import MDStair
open ClearRows Parking OptimalSearch Belt.Reversed
namespace MDStair
set_option maxHeartbeats 900000
variable {k N : Nat} {n : Fin k → Nat}

def removeLabel (j : Number N) (l : List (Number N)) := l.filter (fun i => decide (i≠j))

theorem remove_shorter (j : Number N) (l : List (Number N)) :
    (removeLabel j l).length≤l.length ∧ (j∈l → (removeLabel j l).length<l.length) := by
  induction l with
  | nil => simp [removeLabel]
  | cons i l ih =>
    by_cases same : i=j
    · subst i
      simp [removeLabel] at ih ⊢
      omega
    have eq : removeLabel j (i::l)=i::removeLabel j l := by simp [removeLabel,same]
    rw [eq,List.length_cons,List.length_cons]
    exact ⟨Nat.succ_le_succ ih.1,fun h => Nat.succ_lt_succ
      (ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm same)))⟩

theorem Ring.billOn (R : Ring n N) (bad : Fin k → Bool) (all : List (Fin k))
    (d : Distinct all) (l : List (Number N))
    (claim : ∀ i, i∈all → bad i=true → ∃ j, j∈l ∧ Near k (n i) (R.o i) (cell N j)) :
    total (all.map (fun i => if bad i then 1 else 0))≤l.length := by
  induction all generalizing l with
  | nil => exact Nat.zero_le _
  | cons i all ih =>
    rw [List.map_cons,total]
    by_cases b : bad i=true
    · rw [if_pos b]
      obtain ⟨j,mem,hit⟩ := claim _ (List.mem_cons_self _ _) b
      have less := (remove_shorter j l).2 mem
      have rest := ih d.2 (removeLabel j l) (by
        intro x hx yes
        obtain ⟨a,ma,near⟩ := claim x (List.mem_cons_of_mem _ hx) yes
        have ne : a≠j := by
          intro eq; subst a
          have same := R.sep i x (cell N j) hit near
          exact d.1 (same.symm ▸ hx)
        exact ⟨a,List.mem_filter.mpr ⟨ma,decide_eq_true ne⟩,near⟩)
      omega
    rw [if_neg b,Nat.zero_add]
    exact ih d.2 l (fun x h => claim x (List.mem_cons_of_mem _ h))

theorem Ring.bill (R : Ring n N) (bad : Fin k → Bool) (all : List (Fin k))
    (d : Distinct all) (l : List (Number N))
    (claim : ∀ i, bad i=true → ∃ j, j∈l ∧ Near k (n i) (R.o i) (cell N j)) :
    total (all.map (fun i => if bad i then 1 else 0))≤l.length :=
  R.billOn bad all d l (fun i _ => claim i)

end MDStair
#print axioms MDStair.Ring.billOn
#print axioms MDStair.Ring.bill
