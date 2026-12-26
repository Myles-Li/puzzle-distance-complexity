-- SPDX-License-Identifier: MIT
-- 给定任意非空的好盘集合，取最小半格差。清单允许重复，最小值自动去重。
import AvgDistance
import AvgSpread
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n D t : Nat} {A C : Board} {G : Board → Prop}

def trial (G : Board → Prop) (A : Board) (t : Nat) :=
  ∃ C L, G C ∧ diff L A C ∧ L.length≤2*t

noncomputable def radius (G : Board → Prop) (A : Board) := by
  let _ := Classical.propDecidable (∃ t, trial G A t)
  exact if h : ∃ t, trial G A t then (minimum id h).choose else 0

theorem radius_le (h : trial G A t) : radius G A≤t := by
  have all : ∃ s, trial G A s := ⟨_,h⟩
  unfold radius
  rw [dif_pos all]
  exact (minimum id all).choose_spec.2 t h

theorem radius_ok (ex : ∃ C, Regular n C ∧ G C) (a : Regular n A) :
    trial G A (radius G A) := by
  obtain ⟨C,c,ok⟩ := ex
  have cover : diff (area n n) A C := by
    intro p ne
    apply (amem _ _ _).mpr
    by_cases e : A p=p
    · exact c.ok _ (fun eq => ne (e.trans eq.symm))
    exact a.ok _ e
  have all : ∃ t, trial G A t :=
    ⟨(area n n).length,C,area n n,ok,cover,by omega⟩
  unfold radius
  rw [dif_pos all]
  exact (minimum id all).choose_spec.1

theorem radius_zero (h : G A) : radius G A=0 := by
  apply Nat.eq_zero_of_le_zero
  exact radius_le ⟨A,[],h,fun _ ne => False.elim (ne rfl),by decide⟩

theorem radius_lip (ex : ∃ C, Regular n C ∧ G C) : lip n (radius G) := by
  intro A C _ c e
  obtain ⟨p,q,m⟩ := e
  obtain ⟨Z,L,z,d,le⟩ := radius_ok (G:=G) ex c
  apply radius_le
  refine ⟨Z,p::q::L,z,?_,by simp only [List.length_cons];omega⟩
  intro x ne
  by_cases xp : x=p
  · simp [xp]
  by_cases xq : x=q
  · simp [xq]
  have v := d x (fun eq => ne ((m _ xp xq).trans eq))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)

def good (n D : Nat) (A : Board) := Regular n A ∧ wins n A ∧ opt n A ≤ rawMD n A+D

theorem good_exists (hn : 5≤n) (D : Nat) : ∃ C, Regular n C ∧ good n D C := by
  have r : Regular n id := ⟨fun {_ _} h => h,fun _ ne => False.elim (ne rfl),
    fun _ h => h,fun _ _ _ _ h => h,fun _ h => ⟨_,h,rfl⟩⟩
  have stay : Run n id id (corner n) (corner n) 0 := .stop (at_goal hn)
  exact ⟨id,r,r,⟨_,_,stay⟩,Nat.le_trans (opt_le stay) (Nat.zero_le _)⟩

theorem close_solved (hn : 5≤n) (a : Regular n A) (w : wins n A)
    (h : radius (good n D) A≤t) : opt n A≤rawMD n A+D+spare n t := by
  obtain ⟨C,L,⟨c,win,fast⟩,d,l⟩ := radius_ok (G:=good n D) (good_exists hn D) a
  have x := transfer (d:=t) hn w c win d (by omega)
  omega

end BoardSpread
#print axioms BoardSpread.radius_lip
#print axioms BoardSpread.close_solved
