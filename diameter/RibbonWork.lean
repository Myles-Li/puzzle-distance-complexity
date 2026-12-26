-- SPDX-License-Identifier: MIT
-- 组合七项可直接在对象上计数的量。只统计列出的事件，不把它们等同于机器指令。
import RibbonMask
namespace AIG.Frame.Work
open ArcNet Marked DirectedTRVB

variable {B : Type}

def slots (q : Bool → Arc B → Probe.Answer B) : List B → Nat
  | [] => 0
  | v::vs => (q false (v,false)).calls + (q false (v,true)).calls +
    (q true (v,false)).calls + (q true (v,true)).calls + slots q vs

theorem slots_bound {q : Bool → Arc B → Probe.Answer B} {n : Nat}
    (h : ∀ b e, (q b e).calls ≤ n) (vs : List B) : slots q vs ≤ vs.length*(4*n) := by
  induction vs with
  | nil => simp [slots]
  | cons v vs ih =>
    have q₀ := h false (v,false)
    have q₁ := h false (v,true)
    have q₂ := h true (v,false)
    have q₃ := h true (v,true)
    rw [slots,List.length_cons,Nat.succ_mul]
    omega

theorem product {a b p q r : Nat} (x : a≤p*r) (y : b≤q*r) :
    a*b ≤ (p*q)*(r*r) := by
  have t := Nat.mul_le_mul x y
  rw [Nat.mul_assoc p,Nat.mul_left_comm r q,←Nat.mul_assoc p q] at t
  exact t

structure Cost where
  queue : Nat
  gates : Nat
  slots : Nat
  rows : Nat
  wires : Nat
  lookups : Nat
  flags : Nat
  deriving Repr

def Cost.sum (v : Cost) :=
  v.queue + v.gates + v.slots + v.rows + v.wires + v.lookups + v.flags

theorem estimate {v : Cost} {m G N t c L : Nat}
    (base : 21 ≤ m) (small : G≤m) (pairs : N≤10*(m*m))
    (len : t+3=4*N) (cols : 2*c+m≤m*m) (depth : 2*L≤5*(m*m)+2)
    (q : v.queue≤5*((m*m)*(m*m))) (a : v.gates≤G*(G*(2*G)))
    (u : v.slots≤N*(4*L)) (r : v.rows≤6*N)
    (w : v.wires≤(361+400*c)*(231+100*m)+N)
    (p : 2*v.lookups≤t*(t+3)) (f : v.flags≤2*(t*(t+3))) :
    v.sum ≤ 5400*((m*m)*(m*m)) := by
  have h₂ := Nat.mul_le_mul_right m base
  have h₄ := Nat.mul_le_mul_right (m*m) (show 21≤m*m by omega)
  have a₁ := Nat.mul_le_mul small (show 2*G≤2*m by omega)
  rw [Nat.mul_left_comm m 2] at a₁
  have a₂ := product (show G≤1*(m*m) by omega) (show G*(2*G)≤2*(m*m) by omega)
  have u₁ := product pairs (show 4*L≤12*(m*m) by omega)
  have w₁ := product (show 361+400*c≤201*(m*m) by omega)
    (show 231+100*m≤6*(m*m) by omega)
  have p₁ := product (show t≤40*(m*m) by omega) (show t+3≤40*(m*m) by omega)
  unfold Cost.sum
  omega

variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

def tally (b : Blueprint d is gs z) (x : I → Bool) : Cost :=
  letI := b.q.eq
  let p := b.q.plan
  let vs := p.vertices (Bosboom.vertices (inputs is gs z) (AIG.constraints is gs))
  let l := Cache.seeds b.names (labelFast p x)
  let g := Cache.table b.names (graphFast p) true (fun _ => 0)
  let u := Q (!(x z)) :: Cache.serial 3 (3*count b.names - 1)
  let flags := Mask.blank (3*count b.names - 1) (x z)
  ⟨p.scans, Table.cost d gs x gs.seq.length,slots (Probe.query p) vs.seq,
   b.cache.size,total d is gs z b,CutTree.visits g l.length u l,Mask.accesses g l.length flags l⟩

theorem slot_estimate (b : Blueprint d is gs z) (x : I → Bool) :
    (tally b x).slots ≤ (b.names.seq.length+1)*(4*(b.q.plan.ties+b.q.plan.columns+1)) := by
  letI := b.q.eq
  let p := b.q.plan
  let v := Bosboom.vertices (inputs is gs z) (AIG.constraints is gs)
  have len : (p.vertices v).seq.length = b.names.seq.length + 1 := by
    rw [p.size,packet_size]
    exact congrArg (fun n => n + 4*(p.ties+p.columns)) (base_size is gs z)
  rw [← len]
  apply slots_bound (q:=Probe.query p)
  exact fun a e => (Probe.agrees p a e).2

theorem pairs_small (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :
    (blueprint d is gs z).names.seq.length+1 ≤ 10*(AIG.ports is gs*AIG.ports is gs) := by
  have upper := pairs_bound d is gs z
  have base : originals is gs ≤ 6*AIG.ports is gs := by unfold originals AIG.ports; omega
  dsimp only at upper
  omega

theorem counted (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) (x : I → Bool) :
    let b := blueprint d is gs z
    let m := AIG.ports is gs
    (tally b x).sum ≤ 5400*((m*m)*(m*m)) := by
  let b := blueprint d is gs z
  letI := b.q.eq
  have step {m t r c : Nat} (hi : t=m+4*c) (hr : r=c) (hc : 2*c+m≤m*m) :
      2*(t+r+1)≤5*(m*m)+2 := by omega
  have hp := exact_plan d is gs z
  have hc := columns_bound d is gs z
  have sz : count b.names + 3 = 4*(b.names.seq.length+1) := by rw [count]; omega
  refine estimate (v:=tally b x)
      (by unfold AIG.ports; omega) (G:=gs.seq.length) (by unfold AIG.ports; omega)
      (pairs_small d is gs z) sz hc (step hp.1 hp.2 hc)
      (scans_quartic d is gs z) (Table.cost_le d gs x _) (slot_estimate b x) ?_ ?_ ?_ ?_
  · change b.cache.size ≤ 6*(b.names.seq.length+1)
    rw [Blueprint.cache,Cache.height]
    omega
  · exact Nat.le_trans (total_bound d is gs z) (Nat.le_succ _)
  · exact Cache.reads b.names (graphFast b.q.plan) true (x z) (labelFast b.q.plan x)
  · exact Mask.masks_bound b.names (graphFast b.q.plan) true (x z) (labelFast b.q.plan x)

end AIG.Frame.Work
#print axioms AIG.Frame.Work.counted
