-- SPDX-License-Identifier: MIT
-- 重建主圈中段的真实暂停。对照起盘、暂停盘、终盘确认两种读序的标签位置。
import PayerClusters
import PayerAccess
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Comb
open Payer Axis Nest
variable {n h k i m a z d q : Nat} {v : Bool} {l : Loom n k h} {f : Flow}
  {room : Room n k h (edge q)} {r : Road n k h (edge q)}
  {y : Normal n} {α : Number n}

def pauseAt (r : Road n k h (edge q)) (l : Loom n k h) (m d a : Nat) :=
  compose (first r 0 m d) (l.p.initial a)

theorem Peak.pause_sound (p : Peak l 0 m a) (room : Room n k h (edge q))
    (hi : m+1<k) (hd : d<r.endIdx) (atP : r.spot d=foot n 0 m) :
    Sound n (n,n) (l.p.point 0) (pauseAt r l m d a) := by
  apply Sound.join (b:=corner n 0 m)
  · exact active _ room (Nat.zero_le _) (by omega) hd atP
  have ha := p.count
  have path := @Ring.initial_sound n l.p a (by omega)
  rwa [p.start] at path

theorem Peak.continue_sound (p : Peak l 0 m a) :
    Sound n (l.p.point 0) (seat n 0 m 0) (l.p.remaining a) := by
  have ha := p.count
  have path := @Ring.remaining_sound n l.p a (by omega)
  rw [Ring.next,if_pos (by omega),p.seats 0 (by decide)] at path
  exact @path

theorem Peak.paused (p : Peak l 0 m a) (r : Road n k h (edge q)) (d : Nat) :
    compose (compose (pauseAt r l m d a) (l.p.remaining a)) (afterPeak r l 0 m d)=
      compose (first r 0 m d) (last r l 0 m d) := by
  have ha := p.count
  rw [pauseAt,compose_assoc (first _ _ _ _),l.p.resume_cut (by omega),p.start]
  simp only [last,Loom.leave,Loom.circles,afterPeak,compose_assoc]

theorem Peak.displaced (p : Peak l 0 m a) (hi : m+1<k) (hd : d<r.endIdx) :
    (pauseAt r l m d a (gateAt n 0 m)).pos=foot n 0 m := by
  have ha := p.count
  have moved : first r 0 m d (gateAt n 0 m)=⟨foot n 0 m,1⟩ := by
    rw [first,idle_before (r.rest (Nat.le_of_lt hd) r.last_bound
      (gate_inside (Nat.zero_le _) (by omega))),(in_moves n 0 m).1]
  have off : ¬l.p.Image (foot n 0 m) :=
    fun mem => foot_outside n 0 m k h (l.first_in mem)
  simp only [pauseAt,compose,moved,l.p.initial_free (by omega : a<l.p.count) off]

theorem BandZero.start_in (o : BandZero l z) (v : Bool) (hi : i+1<k) :
    region n k h (origin n v i) := by
  obtain ⟨sz,one,_⟩ := o.mark v hi
  exact l.first_in ⟨_,Nat.lt_of_succ_lt sz,one⟩

theorem BandZero.shifted (o : BandZero l z) (v : Bool) (hi : i+1<k) :
    l.net (origin n v i)=⟨advance n v i,1⟩ := by
  have off : ¬l.s.Image (advance n v i) := by
    intro hit
    have moved := l.blue_support _ hit
    rw [advance,local_actual] at moved
    cases v <;> simp only [blue,stripCol,Bool.false_eq_true,↓reduceIte] at moved <;> omega
  obtain ⟨sz,one,two⟩ := o.mark v hi
  have p := l.p.hit (Nat.lt_of_succ_lt sz)
  rw [Ring.next,if_pos sz,one,two] at p
  simp [Loom.net,compose,p,l.s.free off]

theorem BandZero.paused (o : BandZero l z) (v : Bool) (hi : i+1<k)
    (hm : m+1<k) (ne : i≠m) (hd : d<r.endIdx) :
    (pauseAt r l m d (z+(8*m+4)) (origin n v i)).pos=
      (if i<m then advance n v i else origin n v i) := by
  have idle : first r 0 m d (origin n v i)=⟨origin n v i,0⟩ := by
    have ne₁ : origin n v i≠gateAt n 0 m := by
      simp only [origin,actual,gateAt,port,ne_eq,Prod.mk.injEq]
      omega
    have ne₂ : origin n v i≠corner n 0 m := by
      simp only [origin,actual,corner,lower,ne_eq,Prod.mk.injEq]
      omega
    rw [first,idle_before (r.rest (Nat.le_of_lt hd) r.last_bound (o.start_in v hi))]
    simp [enter,compose,line_adj (pa n 0 m),line_adj (ab n 0 m),ne₁,ne₂]
  have ha := (o.peak hm).count
  obtain ⟨sz,one,two⟩ := o.mark v hi
  rw [pauseAt,idle_before idle]
  by_cases low : i<m
  · have le : z+starts v i<z+(8*m+4) := by unfold starts;split <;> omega
    have mov := l.p.initial_shift (by omega) le
    rw [one,two] at mov
    rw [mov,if_pos low]
  have le : z+(8*m+4)≤z+starts v i := by unfold starts;split <;> omega
  have still := l.p.initial_still (by omega) (Nat.lt_of_succ_lt sz) le
  rw [one] at still
  rw [still,if_neg low]

#print axioms Peak.pause_sound
#print axioms Peak.continue_sound
#print axioms Peak.paused
#print axioms Peak.displaced
#print axioms BandZero.shifted
#print axioms BandZero.paused
theorem BandZero.tag (o : BandZero l z) (v : Bool) (hi : i+1<k)
    (hm : m+1<k) (ne : i≠m) (hd : d<r.endIdx) (frozen : Above (edge q) f)
    (before : ∀ α,y.1 α=(pauseAt r l m d (z+(8*m+4)) ((rowGoal n).1 α)).pos) :
    ∃ α, Tagged n ((gate room r l).board (1,1) f) y v m i α := by
  have pos : 0<n := by have := room.left;omega
  have here := o.start_in v hi
  obtain ⟨inB,notBlank,_⟩ := region_valid room here
  obtain ⟨α,eq⟩ := (goal_full pos).2 _ inB notBlank
  refine ⟨α,eq,?_,?_⟩
  · change (f (send r l ((rowGoal n).1 α))).pos=_
    have up := (region_valid room (l.net_in here)).2.2
    rw [eq,send_in r l here,frozen _ (Int.le_of_lt up),o.shifted v hi]
  rw [before,eq,o.paused v hi hm ne hd]

theorem BandZero.verify {g t : Flow} (o : BandZero l z) (hm : 2*m+1<k)
    (large : n-1≤m*m)
    (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (upper : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (frozen : Above (edge q) f)
    (route : Route n ((gate room r l).board (edge q,3) t) ((gate room r l).board (1,1) f)) :
    Verified n ((gate room r l).board (1,1) f) := by
  let G := gate room r l
  have pos : 0<n := by have := room.left;omega
  obtain ⟨id,index⟩ := port_exists room r l (Nat.zero_le _) (by omega : m<k)
  obtain ⟨α,home⟩ := (goal_full pos).2 _ (G.valid _ (G.legal id)).1 (G.valid _ (G.legal id)).2.1
  obtain ⟨d,hd,atP⟩ := r.access (Nat.zero_le _) (by omega : m<k)
  have p := o.peak (by omega : m+1<k)
  have enter : G.Inlet id (compose (compose (pauseAt r l m d (z+(8*m+4)))
      (l.p.remaining (z+(8*m+4)))) (afterPeak r l 0 m d)) := by
    rw [p.paused]
    intro x
    rw [show G.port id=gateAt n 0 m from index]
    exact bill r l room (Nat.zero_le _) (by omega) hd atP x
  obtain ⟨x,y,step⟩ := legs pos enter home seal metric eq
    (p.pause_sound room (by omega) hd atP) p.continue_sound
    (afterPeak_sound l room (Nat.zero_le _) (by omega) hd atP) upper last route
  have keep : G.Frozen f := fun w h => frozen w (Int.le_of_lt (G.valid w h).2.2)
  obtain ⟨a,b,c,p1,p2,p3,bill⟩ := step.paths
  refine ⟨y,α,a+b,c,step.right,G.rest keep _ home,?_,p1.join p2,p3,bill,?_⟩
  · have pin : (rowGoal n).1 α=gateAt n 0 m := home.trans index
    rw [step.before,pin,p.displaced (by omega) hd]
    simp [foot,gateAt,actual,floor,port]
  intro v
  apply cluster_order step.right large
  intro i hi ne
  exact o.tag v (by omega) (by omega) ne hd frozen step.before

#print axioms BandZero.tag
#print axioms BandZero.verify

-- MARKER
end Geo.Comb
