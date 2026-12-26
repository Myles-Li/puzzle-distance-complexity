-- SPDX-License-Identifier: MIT
-- 在原保护子句的两方向中显式保留全部通用输入位。
import LoopQInput
namespace LoopLock.Quant
open Network Sparse
open SAT (Truth Formula Choice Raw names numbered)
variable {q : Nat} (cs : Raw)

def form (q : Nat) := protect (padded cs q)
def solved (f : Formula) (v : Truth) :=
  ∀ j, j<f.clauses → ∃ i, i<f.vars ∧ f.has i j (v i)=true

theorem key_bound (i : Fin q) : key cs i < (form cs q).vars := by
  have s := key_lt cs i
  unfold form protect slack
  dsimp only
  omega

theorem solution_hits (z : Raw) (v : Truth) :
    solved (protect z) v ↔ ∀ j, j<2*z.length+1 → Hits v (protectedC z j) := by
  constructor
  · intro h j hj
    obtain ⟨i,_,m⟩ := h j hj
    exact ⟨i,by simpa [protect] using m⟩
  intro h j hj
  obtain ⟨i,m⟩ := h j hj
  exact ⟨i,protected_limited _ _ _ m,by simpa [protect] using m⟩

open Classical in
theorem protected_accept (b : Fin q → Bool) :
    (∃ x : Truth, agrees cs b x ∧ solved (form cs q) x) ↔ Accept cs b := by
  rw [locked_hits]
  simp only [form,solution_hits]
  let z := padded cs q
  change (∃ x : Truth, agrees cs b x ∧ ∀ j, j<2*z.length+1 → Hits x (protectedC z j)) ↔
    ∃ v : Truth, agrees cs b v ∧ ∀ j, j<z.length → Hits v (numbered z j)
  constructor
  · rintro ⟨x,read,h⟩
    have off : x (slack z)=false := by
      have a := h (2*z.length) (by omega)
      rw [last_at,hits_cons] at a
      exact a.resolve_right (by simp [Hits])
    refine ⟨x,read,?_⟩
    intro j hj
    have l := h j (by omega)
    have r := h (z.length+j) (by omega)
    rw [left_at hj,leftC,hits_cons,hits_cons,off] at l
    rw [right_at hj,rightC,hits_cons] at r
    rw [hits_split]
    rcases l with contra|b|c
    · cases contra
    · exact Or.inr (r.resolve_left (by rw [b]; decide))
    · exact Or.inl c
  · rintro ⟨x,read,h⟩
    let y := fun i => if i<(names z).length then x i else if i=slack z then false
        else decide (¬Hits x (fstPort (numbered z (i-(names z).length))))
    have ro : ∀ i, i<(names z).length → y i=x i :=
      fun _ hi => by simp [y,hi]
    have off : y (slack z)=false := by
      have ne : ¬slack z<(names z).length := by unfold slack; omega
      simp [y,ne]
    have auxv : ∀ j, j<z.length → y (aux z j)=
        decide (¬Hits x (fstPort (numbered z j))) := by
      intro j hj
      have ne : ¬aux z j<(names z).length := by unfold aux; omega
      have nt : aux z j≠slack z := by unfold aux slack; omega
      have eq : aux z j-(names z).length=j := by unfold aux; omega
      simp [y,ne,nt,eq]
    refine ⟨y,fun i => (ro _ (key_lt cs i)).trans (read i),?_⟩
    intro j hj
    by_cases l : j<z.length
    · rw [left_at l,leftC,hits_cons,hits_cons,auxv j l]
      by_cases ok : Hits x (fstPort (numbered z j))
      · exact Or.inr (Or.inr (hits_transfer (parts_limited _ _).1 ro ok))
      · exact Or.inr (Or.inl (decide_eq_true ok))
    · by_cases r : j<2*z.length
      · let k := j-z.length
        have b : k<z.length := by dsimp only [k]; omega
        have eq : j=z.length+k := by dsimp only [k]; omega
        rw [eq,right_at b,rightC,hits_cons,auxv k b]
        rcases (hits_split _ _).mp (h k b) with ok|ok
        · exact Or.inl (decide_eq_false (fun no => no ok))
        · exact Or.inr (hits_transfer (parts_limited _ _).2 ro ok)
      · rw [show j=2*z.length by omega,last_at,hits_cons]
        exact Or.inl off

theorem specified {f : Formula} {x : Truth} (h : solved f x) :
    ∃ w, allowed f x w ∧ ∀ j, j<f.clauses → w j<f.vars := by
  have pick : ∀ j, ∃ i, j<f.clauses → i<f.vars ∧ f.has i j (x i)=true := by
    intro j
    by_cases hj : j<f.clauses
    · obtain ⟨i,z⟩ := h j hj
      exact ⟨i,fun _ => z⟩
    exact ⟨0,fun u => False.elim (hj u)⟩
  exact ⟨fun j => Classical.choose (pick j),fun j hj _ =>
    (Classical.choose_spec (pick j) hj).2,fun j hj => (Classical.choose_spec (pick j) hj).1⟩

end LoopLock.Quant
#print axioms LoopLock.Quant.protected_accept

