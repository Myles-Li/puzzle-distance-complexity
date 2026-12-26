-- SPDX-License-Identifier: MIT
-- 取方盘底部两行组成严格回路。右下角向左出发，依次扫过整行，再由上行返回。
import ExactComparisons
namespace MDStair.Strip
open ClearRows Parking OptimalSearch Belt.Reversed MDPad Grid
set_option maxHeartbeats 900000
variable (u : Nat)

def lo (i : Nat) : Pos := ((u:Int)+2,(u:Int)+2-i)
def hi (i : Nat) : Pos := ((u:Int)+1,(i:Int)+1)
def path := run (fun i => lo u (i+1)) (u+1) ++ run (hi u) (u+2)
def word := path u ++ [corner (u+2)]

theorem path_eq : corner (u+2)::path u =
    run (lo u) (u+2) ++ run (hi u) (u+2) := by
  have h : lo u 0=corner (u+2) := by simp [lo,corner]
  rw [run_succ (lo u) (u+1),h]
  rfl

theorem length : (path u).length+1=4+2*u := by
  rw [path,List.length_append,run_length,run_length]
  omega

theorem ends : ∃ l, path u=head (u+2)::(l++[tail (u+2)]) := by
  have h : lo u 1=head (u+2) := by
    simp only [lo,head,Prod.mk.injEq]
    omega
  have t : hi u (u+1)=tail (u+2) := by
    simp only [hi,tail,Prod.mk.injEq]
    omega
  rw [path,run_succ,run_last (hi u) (u+1),t,List.cons_append,←List.append_assoc]
  rw [show 0+1=1 from rfl,h]
  exact ⟨_,rfl⟩

theorem chain : Chain (corner (u+2)) (path u) (corner (u+2)) := by
  have a : Trail (corner (u+2)) (run (lo u) (u+2)) (hi u 0) := by
    have h := run_trail (lo u) (by intro i; unfold lo Adj; omega) (u+1)
    rw [run_last (lo u) (u+1)]
    rw [show corner (u+2)= lo u 0 by simp [lo,corner]]
    apply h.join
    refine ⟨rfl,?_⟩
    change Adj (lo u (u+1)) (hi u 0)
    unfold lo hi Adj
    omega
  have b : Trail (hi u 0) (run (hi u) (u+2)) (corner (u+2)) := by
    have h := run_trail (hi u) (by intro i; unfold hi Adj; omega) (u+1)
    rw [run_last (hi u) (u+1)]
    apply h.join
    refine ⟨rfl,?_⟩
    change Adj (hi u (u+1)) (corner (u+2))
    unfold hi corner Adj
    omega
  have t := a.join b
  rw [←path_eq] at t
  exact t.2

theorem clean : Distinct (corner (u+2)::path u) := by
  rw [path_eq]
  apply cleanJoin
  · apply run_clean; intro i j eq; simp only [lo,Prod.mk.injEq] at eq; omega
  · apply run_clean; intro i j eq; simp only [hi,Prod.mk.injEq] at eq; omega
  intro p h q
  obtain ⟨i,_,rfl⟩ := run_mem.mp h
  obtain ⟨j,_,eq⟩ := run_mem.mp q
  simp only [lo,hi,Prod.mk.injEq] at eq
  omega

theorem valid (p : Pos) (m : p∈path u) : InBoard (u+2) p := by
  have b := List.mem_cons_of_mem (corner (u+2)) m
  rw [path_eq,memJoin,run_mem,run_mem] at b
  rcases b with ⟨i,h,rfl⟩|⟨i,h,rfl⟩
  · unfold InBoard lo; omega
  · unfold InBoard hi; omega

theorem at_head : head (u+2)∈path u := by
  obtain ⟨l,h⟩ := ends u
  rw [h]
  exact List.Mem.head _

theorem singleton {p z : Pos} (h : Old 1 z p) : p=z := by
  unfold Old InBoard undo at h
  apply Prod.ext <;> omega

-- 一格关口无数字牌，故不占用任何环外位置。
def ring : Ring (fun _ : Fin 1 => 1) (u+2) where
  o _ := head (u+2)
  cells := path u
  positive := by decide
  sides _ := by decide
  big := by omega
  ends := ends u
  route := chain u
  clean := clean u
  valid := valid u
  gates _ := at_head u
  fits _ p h := by
    rw [singleton h]
    exact ⟨valid _ _ (at_head u),fun e => (clean u).1 (e ▸ at_head u)⟩
  avoid _ _ _ h := h.2 (singleton h.1)
  sep i j _ _ _ := Fin.ext (by omega)

def board := (ring u).base
theorem score : Geo.score (u+2) (board u)=4+2*u :=
  (ring u).bare.length.trans (length u)
theorem supplied : Track (board u) (word u) (rowGoal (u+2)) := (ring u).bare.track
theorem exact_size : (word u).length=Geo.score (u+2) (board u) := by
  rw [word,List.length_append,score]
  exact length u

#print axioms score
#print axioms supplied
end MDStair.Strip
