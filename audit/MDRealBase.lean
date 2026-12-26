-- SPDX-License-Identifier: MIT
-- 从平面格点到标准行序盘的双射以及稀疏索引。
import MDReal
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit MDScene ClearRows Parking Belt.Reversed
variable {n : Nat} {s t : Stock} {x y z u : Cell} {i j : Number n}

theorem turn_twice (n : Nat) (x : Cell) : turn n (turn n x)=x := by
  apply Prod.ext <;> simp only [turn] <;> omega

theorem turn_inj (e : turn n x=turn n y) : x=y := by
  have := congrArg (turn n) e
  rwa [turn_twice,turn_twice] at this

@[simp] theorem turn_empty (n : Nat) : turn n (0,0)=((n:Int),(n:Int)) := by simp [turn]
@[simp] theorem turn_home (n : Nat) (i : Number n) : turn n (home n i)=cell n i :=
  turn_twice _ _

theorem turn_ok : InBoard n (turn n x) ↔ inside n x := by
  simp only [InBoard,inside,turn]; omega

theorem turn_adj : Adj (turn n x) (turn n y) ↔ md x y=1 := by
  simp only [Adj,turn,md]; omega

theorem turn_md (n : Nat) (x y : Cell) : Geo.md (turn n y) (turn n x)=md x y := by
  simp only [Geo.md,turn,md]; omega

theorem home_ok (i : Number n) : inside n (home n i) ∧ home n i≠(0,0) := by
  obtain ⟨valid,off⟩ := cell_inside n i
  refine ⟨turn_ok.mp (by rwa [turn_home]),?_⟩
  intro e
  have := congrArg (turn n) e
  rw [turn_home,turn_empty] at this
  exact off this

theorem home_inj (e : home n i=home n j) : i=j := cell_inj n i j (turn_inj e)

theorem home_full (fit : inside n z) (nz : z≠(0,0)) : ∃ i, home n i=z := by
  let p := turn n z
  have valid : InBoard n p := turn_ok.mpr fit
  have off : p≠(n,n) := fun e => nz (turn_inj (e.trans (turn_empty n).symm))
  let i : Number n := ⟨offset n p,valid_offset valid off⟩
  have e : cell n i=p := by
    unfold InBoard at valid
    have hn : 0<n := by omega
    have rv : ((p.1-1).toNat:Int)=p.1-1 := Int.toNat_of_nonneg (by omega)
    have cv : ((p.2-1).toNat:Int)=p.2-1 := Int.toNat_of_nonneg (by omega)
    have h : (p.2-1).toNat<n := by omega
    simp only [cell,i,offset,Nat.mul_add_div hn,Nat.mul_add_mod,
      Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]
    apply Prod.ext <;> dsimp only <;> omega
  exact ⟨i,by rw [home,e]; exact turn_twice n z⟩

theorem fst_hit (h : (x,z)∈s) : x∈s.map Prod.fst := List.mem_map.mpr ⟨_,h,rfl⟩
theorem snd_hit (h : (x,z)∈s) : z∈s.map Prod.snd := List.mem_map.mpr ⟨_,h,rfl⟩

theorem fst_case (h : x∈s.map Prod.fst) : ∃ z, (x,z)∈s := by
  obtain ⟨⟨a,z⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨z,mem⟩
theorem snd_case (h : z∈s.map Prod.snd) : ∃ x, (x,z)∈s := by
  obtain ⟨⟨x,b⟩,mem,rfl⟩ := List.mem_map.mp h
  exact ⟨x,mem⟩

theorem src_unique (fresh : Fresh (s.map Prod.fst)) (hx : (x,z)∈s) (hy : (x,u)∈s) :
    z=u := by
  induction s with
  | nil => simp at hx
  | cons e s ih =>
    rw [List.map_cons,Fresh] at fresh
    rcases List.mem_cons.mp hx with he|tailX
    · subst e
      rcases List.mem_cons.mp hy with he|tailY
      · exact (congrArg Prod.snd he).symm
      exact False.elim (fresh.1 (fst_hit tailY))
    rcases List.mem_cons.mp hy with he|tailY
    · subst e; exact False.elim (fresh.1 (fst_hit tailX))
    exact ih fresh.2 tailX tailY

theorem locate_hit (fresh : Fresh (s.map Prod.snd)) (hx : (x,z)∈s) :
    locate s z=x := by
  induction s with
  | nil => simp at hx
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    rw [List.map_cons,Fresh] at fresh
    rcases List.mem_cons.mp hx with h|hx
    · cases h; simp [locate]
    have ne : b≠z := fun e => fresh.1 (e.symm ▸ snd_hit hx)
    simp [locate,ne,ih fresh.2 hx]

theorem locate_none (off : z∉s.map Prod.snd) : locate s z=z := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨a,b⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at off
    simp [locate,Ne.symm off.1,ih off.2]

theorem locate_cases (fresh : Fresh (s.map Prod.snd)) (z : Cell) :
    (locate s z,z)∈s ∨ (z∉s.map Prod.snd ∧ locate s z=z) := by
  by_cases h : z∈s.map Prod.snd
  · obtain ⟨x,hx⟩ := snd_case h
    exact Or.inl (by rwa [locate_hit fresh hx])
  exact Or.inr ⟨h,locate_none h⟩

end MDJoin
