-- SPDX-License-Identifier: MIT
import GridContacts
import MarkedChain
/-!
同一输入的两种取值共用一条直管，但第二臂不同。
第二臂和直管是否被同一管外分量触及，给出从轨迹直接读出这一输入的算法。
-/
namespace Grid.Scan
open DirectedTRVB Marked Physical TileCharge
variable {W I : Type} [DecidableEq W] (e : Enum W) (d : Digraph W)
    (m : I → Edge W) (j : I)

def spokeID := virtualPipe e false (attach (m j).1 true (!(m j).2))

theorem spoke_ne : tagPipe e m j ≠ spokeID e m j :=
  fun h => not_attach _ _ _ _ _ (virtual_inj e false h)

theorem outgoing (a : Hub W) (t : Tube W) (ne : t≠cut) :
    virtualPipe e false t ∈ (net e d true (fun _ => 0)).legs (idHub e a) ↔ t∈arms d a := by
  rw [net,encoded,List.mem_map]
  have same := common_label e true a t ne
  constructor
  · rintro ⟨u,hu,eq⟩
    exact (pipe_inj e true a (eq.trans same.symm)) ▸ hu
  exact fun h => ⟨_,h,same⟩

theorem spoke_arm (away : (m j).1≠none) (s : Bool) :
    attach (m j).1 true (!(m j).2) ∈ arms d (.arc (pins m (j,s))) ↔ s=true := by
  cases h : m j with
  | mk p t =>
    cases p with
    | none => simp [h] at away
    | some w =>
      cases s <;> simp [pins,partner,arms,h,attach]
      split <;> simp

theorem spoke_value (away : (m j).1≠none) (s : Bool) :
    spokeID e m j ∈ (net e d true (fun _ => 0)).legs (tagged e m (j,s)) ↔ s=true := by
  have ne : attach (m j).1 true (!(m j).2) ≠ cut := by
    cases h : (m j).1 with
    | none => contradiction
    | some => simp [attach,cut]
  rw [spokeID,tagged,outgoing e d _ _ ne]
  exact spoke_arm d m j away s

theorem spoke_decode (away : (m j).1≠none) {x : I → Bool} {vs : List Nat}
    (lab : DirectedTRVB.Selected e m x vs) (w : Nat) (mem : w∈vs)
    (len : ((net e d true (fun _ => 0)).legs w).length=4)
    (hit : tagPipe e m j ∈ (net e d true (fun _ => 0)).legs w) :
    spokeID e m j ∈ (net e d true (fun _ => 0)).legs w ↔ x j=true := by
  obtain ⟨a,rfl⟩ := DirectedTRVB.legal e d _ _ w len
  obtain ⟨s,rfl⟩ := (pin_wire e d true (fun _ => 0) m j a).mp hit
  have eq := (lab j s).mp mem
  rw [←eq]
  exact spoke_value e d m j away s

#print axioms spoke_decode


variable {n : Nat} {β : Pos n} {B : Board n} {r : RootPlan} {s vis : List Cell}
    {a : Zone} {zs os ss : Zones} {i : Bool} {vs : List Nat}

def recover (tube : Pipe) (vis : List Cell) (j : I) :=
  paired tube vis (tagPipe e m j) (spokeID e m j)

theorem recover_eq (away : ∀ i, (m i).1≠none)
    (st : RootStatic r β B) (foot : Footprint r vis s)
    (g : Groups r s a zs os [] ss) (rc : Recovery r a os i vs)
    (sg : r.g=net e d true (fun _ => 0)) (sr : r.rest=rest e)
    {x : I → Bool} (lab : DirectedTRVB.Selected e m x vs) :
    recover e m r.tube vis=x := by
  funext j
  apply read_bit st foot g rc _ (spoke_ne e m j)
  · rw [sg]
    exact spoke_decode e d m j (away j) lab
  · rw [sr]
    exact (active_pin e m j (away j)).1

#print axioms recover_eq

end Grid.Scan
