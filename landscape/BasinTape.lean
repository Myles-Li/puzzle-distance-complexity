/-
SPDX-License-Identifier: MIT
把上行和下行带放在第 m+1 行及以下。顶部 m 行在编码、消码期间完全不动。
-/
import BasinCycle
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest
namespace Geo.Basin
set_option maxHeartbeats 1300000
variable {n q b k : Nat} {a h : Int} {f g : Flow}

def Protected (h : Int) (f : Flow) :=
  (∀ v, v.1<h → f v=⟨v,0⟩) ∧ (∀ v, h≤v.1 → h≤(f v).pos.1)

theorem Protected.join (left : Protected h f) (right : Protected h g) :
    Protected h (compose f g) := by
  constructor
  · intro v lo
    rw [idle_before (left.1 v lo)]
    exact right.1 v lo
  intro v hi
  exact right.2 _ (left.2 v hi)

theorem protect_up (up : Upward a f) (room : h≤a-2) : Protected h f := by
  constructor
  · intro v lo
    rcases up v with e|m
    · exact e
    exfalso
    omega
  intro v hi
  rcases up v with e|m
  · rw [e]; exact hi
  omega

theorem protect_down (down : Downward a g) (room : h≤a-2) : Protected h g := by
  constructor
  · intro v lo
    rcases down v with e|m
    · exact e
    exfalso
    omega
  intro v hi
  rcases down v with e|m
  · rw [e]; exact hi
  omega

def Kept (p : Nat → Perm q) (b k : Nat) (f : Flow) :=
  ∀ j : Nat, b≤j → j<k → ∀ i : Fin q,
    (f (sample q j i)).pos=stored q j ((p j).to i)

def Packet (n q b k : Nat) :=
  ∃ t : Flow, ∀ p : Nat → Perm q, ∃ f g : Flow,
    Sound n (edge k,1) (edge b,1) f ∧ Sound n (edge b,1) (edge k,3) g ∧
    Above (edge k) f ∧ Sealed (edge k) t ∧ Metric t ∧ compose f g=t ∧
    Kept p b k f ∧ Protected (edge b) f ∧ Protected (edge b) g

theorem packet_empty (size : 3≤n) (bound : edge b≤n) (q : Nat) : Packet n q b b := by
  let t := line (edge b,1) (edge b,3)
  refine ⟨t,fun _ => ⟨unit,t,sound_unit _ _,?_,fun _ _ => rfl,?_,?_,
    unit_compose _,?_,⟨fun _ _ => rfl,fun _ hi => hi⟩,?_⟩⟩
  · apply sound_line <;> simp [InBoard] <;> unfold edge at * <;> omega
  · constructor
    · intro v top
      unfold high at top
      dsimp only [t]
      rw [line_right (by decide)]
      split
      · exfalso; omega
      rfl
    intro v row
    dsimp only [t]
    rw [line_right (by decide)]
    split <;> exact row
  · intro v
    dsimp only [t]
    rw [line_right (by decide)]
    split <;> simp [md] <;> omega
  · intro j lo hi
    omega
  constructor
  · intro v lo
    dsimp only [t]
    rw [line_right (by decide),if_neg (by omega)]
  intro v hi
  dsimp only [t]
  rw [line_right (by decide)]
  split <;> exact hi


theorem keep_more {p : Nat → Perm q} (up : Upward (axis k) f) (prior : Above (edge k) g)
    (read : Kept p b k g)
    (new : ∀ i : Fin q, (f (axis k+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (axis k+2,140*(q:Int)+4*(((p k).to i).val:Int))) :
    Kept p b (k+1) (compose f g) := by
  intro j lo hi i
  by_cases e : j=k
  · subst j
    change (compose f g (axis k+1,144*(q:Int)+1+4*(i.val:Int))).pos=_
    rw [idle_after,new]
    · rfl
    apply prior
    rw [new]
    simp only [edge_low]
    omega
  rw [idle_before]
  · exact read j lo (by omega) i
  apply unchanged up
  simp only [high,axis,sample]
  omega

theorem packet_step (inner : Packet n q b k) (below : b≤k)
    (outer : Ribbon n q (axis k)) : Packet n q b (k+1) := by
  obtain ⟨t,run⟩ := inner
  obtain ⟨z,band⟩ := outer
  refine ⟨nested (axis k) z t,?_⟩
  intro p
  obtain ⟨r,s,gr,gs,bound,seal,short,old,read,safeR,safeS⟩ := run p
  obtain ⟨f,g,gf,gg,up,down,eq,tight,obs⟩ := band (p k)
  have eq₀ : compose f g=z := funext eq
  have bound₀ : Sealed (axis k+6) z := eq₀ ▸ shell_bound up down
  have bound₁ : Sealed (axis k-2) t := by rw [←edge_low]; exact seal
  have room : edge b≤axis k-2 := by unfold edge axis; omega
  refine ⟨compose f r,compose s g,?_,?_,?_,?_,nested_metric _ tight short,?_,
    keep_more up bound read obs,(protect_up up room).join safeR,
    safeS.join (protect_down down room)⟩
  · rw [edge_high]
    apply Sound.join (b:=(axis k-2,1))
    · exact @gf
    rw [←edge_low]
    exact @gr
  · rw [edge_high]
    apply Sound.join (b:=(axis k-2,3))
    · rw [←edge_low]
      exact @gs
    exact @gg
  · intro v le
    have idle : f v=⟨v,0⟩ := by
      rw [edge_high] at le
      rcases up v with e|e
      · exact e
      exfalso; omega
    rw [idle_before idle]
    exact bound _ (by rw [edge_high] at le; rw [edge_low]; omega)
  · rw [edge_high]
    exact nested_bound bound₁ bound₀
  funext v
  rw [←compose_assoc,compose_assoc f r s,old,nested_id up down bound₁,eq₀]

theorem packets (two : 2≤q) (fit : 256*q≤n) (room : edge (b+k)≤n) : Packet n q b (b+k) := by
  induction k with
  | zero => exact packet_empty (by omega) room _
  | succ k ih =>
    simp only [Nat.add_succ] at *
    apply packet_step (ih (by unfold edge at *; omega)) (by omega)
    apply ribbon two fit <;> unfold edge at room <;> unfold axis <;> omega

#print axioms packets
end Geo.Basin
