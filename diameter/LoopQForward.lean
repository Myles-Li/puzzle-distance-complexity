-- SPDX-License-Identifier: MIT
-- 原变量链的两种方向均保留。只有进链处增加一次与指定输入值相符的检查。
import LoopQDef
namespace LoopLock.Quant
open Network Sparse
open SAT (Truth Formula Raw Node Choice)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw) (b : Fin q → Bool)
    {x : Truth} {w : Choice} {i j : Nat}

def direction (d : Bool) := if d then cut cs true b else flipE (cut cs true b)

theorem entry (read : agrees cs b x) (i : Nat) {d : Bool} (e : x i=d) :
    cut cs true b (K i) (branch i d)=true := by
  have a : arc (form cs q) (K i) (branch i d)=true := by cases d <;> simp [branch,arc]
  rw [cut,a]
  simp only [permit]
  cases h : ownerAt cs q i with
  | none => rfl
  | some j =>
    have k := (ownerAt_eq cs j).mp h
    have y := read j
    rw [k,e] at y
    simp [y]

theorem q_piece (h : allowed (form cs q) x w) (hi : i<(form cs q).vars) (hj : j<span (form cs q) i) :
    Track (direction cs b (x i)) (G i j)
      (pieceTail (form cs q) w i j ++ [G i (j+1)]) (G i (j+1)) := by
  by_cases e : w (site (form cs q) i j)=i
  · have z := h _ (site_bound hj) (by omega)
    rw [e] at z
    cases t : x i <;> rw [t] at z <;>
      simp [direction,cut,permit,pieceTail,Track,e,flipE,arc,z]
  · cases x i <;> simp [direction,cut,permit,pieceTail,Track,e,flipE,arc]

theorem q_body (h : allowed (form cs q) x w) (hi : i<(form cs q).vars) {k : Nat} (hk : k≤span (form cs q) i) :
    bridge (direction cs b (x i)) (L i) (body (form cs q) w i k) (G i k) := by
  induction k with
  | zero =>
    cases x i <;> simp [bridge,direction,cut,permit,body,Track,arc,flipE]
  | succ k ih =>
    have left := ih (by omega)
    have right : bridge (direction cs b (x i)) (G i k) (pieceTail (form cs q) w i k) (G i (k+1)) :=
      q_piece cs b h hi (by omega)
    have e : piece (form cs q) w i k=G i k :: (pieceTail (form cs q) w i k) := by
      unfold piece pieceTail; split <;> rfl
    rw [body,e]
    exact left.cat right

theorem q_core (h : allowed (form cs q) x w) (hi : i<(form cs q).vars) :
    bridge (direction cs b (x i)) (L i) (core (form cs q) w i) (U i) := by
  have g := q_body cs b h hi (Nat.le_refl _)
  apply g.last
  cases x i <;> simp [direction,cut,permit,flipE,arc]

theorem q_row (read : agrees cs b x) (h : allowed (form cs q) x w) (hi : i<(form cs q).vars) :
    bridge (cut cs true b) (K i) (row (form cs q) x w i) (K (i+1)) := by
  have g := q_core cs b h hi
  cases e : x i with
  | true =>
    rw [e] at g
    rw [row,if_pos e]
    exact bridge.around (E:=cut cs true b) g (entry cs b read i e) (by simp [cut,permit,arc])
  | false =>
    rw [e] at g
    rw [row,if_neg (by simp [e])]
    exact bridge.around (E:=cut cs true b) g.flip (entry cs b read i e) (by simp [cut,permit,arc])

theorem q_through (read : agrees cs b x) (h : allowed (form cs q) x w) {k : Nat} (hk : k≤(form cs q).vars) :
    Track (cut cs true b) (K 0) (through (form cs q) x w k) (K k) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (ih (by omega)).cat (q_row cs b read h (by omega))


theorem compile_yes (h : Accept cs b) :
    Hamiltonian (pool cs q) (compiled (whole cs q) (cut cs true b)) := by
  obtain ⟨x,read,a⟩ := (protected_accept cs b).mpr h
  obtain ⟨w,g,z⟩ := specified a
  exact (q_through cs b read g (Nat.le_refl _)).hamilton (whole_ok cs q) (full_enum g z)

end LoopLock.Quant
#print axioms LoopLock.Quant.compile_yes

