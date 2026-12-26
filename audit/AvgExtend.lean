-- SPDX-License-Identifier: MIT
-- 把合法盘上的格差稳定函数延拓到全部置换。向下取整后，距每一合法锚点收取半格差。
import AvgAmplify
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace BoardSpread
open SharedLine SlideCore ExactShift Freight SharedGrid SampleFlux

open SlideCore.Finishing
variable {n M t : Nat} {A C : Board} {F : Board → Nat} {L : List Cell}

def unit (n : Nat) := 42000*n
def stable (n : Nat) (F : Board → Nat) :=
    ∀ A C, Regular n A → wins n A → Regular n C → wins n C →
    ∀ L, diff L A C → F A≤F C+unit n*((L.length+1)/2)

def extTrial (n : Nat) (F : Board → Nat) (A : Board) (t : Nat) :=
  ∃ C L, Regular n C ∧ wins n C ∧ diff L A C ∧
    t = F C / unit n + (L.length+1)/2

noncomputable def extend (n : Nat) (F : Board → Nat) (A : Board) := by
  let _ := Classical.propDecidable (∃ t, extTrial n F A t)
  exact if h : ∃ t, extTrial n F A t then (minimum id h).choose else 0

theorem extend_le (h : extTrial n F A t) : extend n F A≤t := by
  have all : ∃ s, extTrial n F A s := ⟨_,h⟩
  unfold extend
  rw [dif_pos all]
  exact (minimum id all).choose_spec.2 t h

theorem extend_ok (hn : 5≤n) (a : Regular n A) (F : Board → Nat) :
    extTrial n F A (extend n F A) := by
  obtain ⟨_,C,L,⟨c,w,_⟩,d,_⟩ := show ∃ t, trial (good n 0) A t from
    ⟨_,radius_ok (G:=good n 0) (good_exists hn 0) a⟩
  have all : ∃ s, extTrial n F A s := ⟨_,C,L,c,w,d,rfl⟩
  unfold extend
  rw [dif_pos all]
  exact (minimum id all).choose_spec.1

theorem extend_lip (hn : 5≤n) (F : Board → Nat) : lip n (extend n F) := by
  intro A C _ c e
  obtain ⟨p,q,m⟩ := e
  obtain ⟨Z,L,z,w,d,eq⟩ := extend_ok hn c F
  apply extend_le
  refine ⟨Z,p::q::L,z,w,?_,by simp only [List.length_cons];omega⟩
  intro x ne
  by_cases xp : x=p
  · simp [xp]
  by_cases xq : x=q
  · simp [xq]
  have v := d x (fun eq => ne ((m _ xp xq).trans eq))
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)

theorem unit_pos (hn : 5≤n) : 0<unit n := by unfold unit;omega

theorem extend_lo (a : Regular n A) (w : wins n A) (F : Board → Nat) :
    unit n*extend n F A ≤ F A := by
  have h : extend n F A≤F A / unit n :=
    extend_le ⟨A,[],a,w,fun _ ne => False.elim (ne rfl),by simp⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.mul_div_le _ _)

theorem extend_hi (hn : 5≤n) (a : Regular n A) (w : wins n A) (h : stable n F) :
    F A<unit n*(extend n F A+1) := by
  obtain ⟨C,L,c,v,d,eq⟩ := extend_ok hn a F
  have upper := h A C a w c v L d
  have r := Nat.mod_add_div (F C) (unit n)
  have e := Nat.mod_lt (F C) (unit_pos hn)
  rw [eq,Nat.mul_succ,Nat.mul_add]
  omega
end BoardSpread
#print axioms BoardSpread.extend_lip
#print axioms BoardSpread.extend_hi
