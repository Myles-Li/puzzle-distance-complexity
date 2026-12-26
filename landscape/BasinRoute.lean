/-
SPDX-License-Identifier: MIT
用原盘空格从底边进入行带。对每个选择，先有同一个入口和出口，
上行结束时，所有槽号可读，顶部的预置循环仍未动。
-/
import BasinTape
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest
namespace Geo.Basin
set_option maxHeartbeats 1000000
variable {n q b m : Nat} {h a : Int} {f g t : Flow}

def Route (n q b : Nat) :=
  ∃ t : Flow, Metric t ∧ Protected (edge b) t ∧
    ∀ p : Nat → Perm q, ∃ f g : Flow,
      Sound n (n,n) (edge b,1) f ∧ Sound n (edge b,1) (edge (b+q),3) g ∧
      Protected (edge b) f ∧ compose f g=t ∧ Kept p b (b+q) f

theorem start_safe (size : 1≤n) (hi : h<n) (lo : a≤h) :
    Protected a (Nest.start n h) := by
  constructor
  · intro v row
    exact start_fixed size (by omega) _ (by omega)
  intro v row
  rcases start_split size hi v with idle|⟨high,_⟩
  · rw [idle]; exact row
  omega

theorem journey (two : 2≤q) (fit : 256*q≤n) (room : edge (b+q)<n) : Route n q b := by
  have size : 1≤n := by omega
  have hi : edge (b+q)≤n := by omega
  have lo : edge b≤edge (b+q) := by unfold edge; omega
  have safe := start_safe size room lo
  obtain ⟨t,run⟩ := packets two fit hi
  obtain ⟨_,_,_,_,_,seal,short,eq,_,pf,pg⟩ := run (fun _ => same q)
  have pt : Protected (edge b) t := eq ▸ pf.join pg
  refine ⟨compose (Nest.start n (edge (b+q))) t,start_metric size room seal short,safe.join pt,?_⟩
  intro p
  obtain ⟨f,g,hf,hg,_,_,_,e,read,protect,_⟩ := run p
  refine ⟨compose (Nest.start n (edge (b+q))) f,g,?_,hg,safe.join protect,?_,?_⟩
  · apply Sound.join (b:=(edge (b+q),1))
    · exact @sound_start n (edge (b+q)) size (by unfold edge; omega) hi
    exact @hf
  · rw [compose_assoc,e]
  intro j low high i
  rw [idle_before]
  · exact read j low high i
  apply start_fixed size hi
  simp only [edge,sample]
  omega

theorem spin_metric (metric : Metric t) (safe : Protected ((m:Int)+1) t) (v : XY) :
    md v (t (spin m v)).pos=md v (spin m v)+(t (spin m v)).cost := by
  unfold spin
  split
  · have := safe.2 ((m:Int)+1,1) (Int.le_refl _)
    rw [metric]
    simp only [md]
    omega
  split
  · rw [safe.1 _ (by simp only; omega)]
    rfl
  rw [metric]
  simp [md]

def restore (m : Nat) := line ((m:Int)+1,1) (1,1)
theorem sound_restore (size : 1≤n) (m : Nat) :
    Sound n ((m:Int)+1,1) (1,1) (restore m) := by
  apply sound_line <;> simp [InBoard] <;> omega

theorem restore_safe {v : XY} (row : (m:Int)+1≤v.1) :
    restore m v=⟨v,0⟩ := by
  rw [restore,line_up (by omega),if_neg (by omega)]

theorem restore_shift {v : XY} (low : 2≤v.1) (hi : v.1≤(m:Int)+1) (col : v.2=1) :
    restore m (v.1-1,1)=⟨v,1⟩ := by
  rw [restore,line_up (by omega),if_pos (by exact ⟨rfl,by simp only; omega,by simp only; omega⟩)]
  simp only [Token.mk.injEq,and_true]
  apply Prod.ext <;> simp only <;> omega


theorem restore_effect (safe : Protected ((m:Int)+1) f) (v : XY) (hv : 1≤v.1) :
    let w := (f (spin m v)).pos
    let z := restore m w
    md v w=md v z.pos+z.cost ∧ (z.pos.1<(m:Int)+1 → z.pos=v) := by
  dsimp only
  unfold spin
  split
  · have a := safe.2 ((m:Int)+1,1) (Int.le_refl _)
    rw [restore_safe a]
    exact ⟨rfl,by simp only; omega⟩
  split
  · rename_i h
    rw [safe.1 _ (by simp only; omega)]
    dsimp only
    rw [restore_shift h.2.1 h.2.2 h.1]
    simp only [md]
    exact ⟨by omega,fun _ => trivial⟩
  by_cases hi : (m:Int)+1≤v.1
  · have a := safe.2 v hi
    rw [restore_safe a]
    exact ⟨rfl,by simp only; omega⟩
  have away : v.2≠1 := by omega
  rw [safe.1 _ (by omega)]
  dsimp only
  rw [restore,line_up (by omega),if_neg (by omega)]
  exact ⟨rfl,fun _ => rfl⟩

theorem restore_read {p : Nat → Perm q} (read : Kept p b (b+q) f)
    (eq : (m:Int)+1=edge b) (j : Nat) (lo : b≤j) (hi : j<b+q) (i : Fin q) :
    (restore m (f (spin m (sample q j i))).pos).pos=stored q j ((p j).to i) := by
  have pos := i.isLt
  have col : (sample q j i).2≠1 := by simp only [sample]; omega
  have same : spin m (sample q j i)=sample q j i := by simp [spin,col]
  rw [same,read j lo hi i,restore_safe]
  simp only [stored]
  unfold edge at eq
  omega

#print axioms journey
#print axioms restore_effect
end Geo.Basin
