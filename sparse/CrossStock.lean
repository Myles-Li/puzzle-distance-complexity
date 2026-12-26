-- 把一轮实际覆盖的结论转成每个期末的在途数。允许小段长度不等。
import sparse.CrossTime
import sparse.BatchClock
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Barrier total total_mono total_const total_change zero_total)
variable {h J q H D r p a i t j c b k L N cap : Nat} {e : Spec} {d : Dest}
    {s : Strip k L b} {T : Table} {tick : Dest}

def targets (s : Strip k L b) (d : Dest) (i j : Nat) :=
  if s.wall i≤d j ∧ d j<s.wall (i+1) then 1 else 0

noncomputable def pending (s : Strip k L b) (e : Spec) (d : Dest) (t i j : Nat) :=
  if s.wall i≤d j ∧ d j<s.wall (i+1) then due e d t j else 0

structure Sizes (k L b h H J c : Nat) : Prop where
  large : h+1≤J
  kH : k≤H
  high : H≤2^h
  long : L≤2^h
  pay : 6*b≤H*c
  pos : 0<b

structure Report (s : Strip k L b) (e : Spec) (d tick : Dest) (T : Table)
    (N h J p c cap : Nat) : Prop where
  sep : Barrier e d N s.left
  entry : ∀ i, i<N → s.first≤d i → s.first≤e i
  first : ∀ j, j<N → Region s 0 (d j) → d j=s.first
  last : ∀ j, j<N → Region s (k-1) (d j) → d j=s.dest (k-1)
  service : Enough s e d tick p J c
  arrivals : ∀ i, i<k → ∀ t, t<p*J → span (tick t) (tick (t+1)-tick t) (targets s d i)≤cap
  tags : Dense T s h
  job : ∀ q, q≤h → Signup e T tick h J q p

theorem Report.partial (log : Report s e d tick T N h J p c cap) (le : r≤p) :
    Report s e d tick T N h J r c cap := by
  have l := Nat.mul_le_mul_right J le
  refine ⟨log.sep,log.entry,log.first,log.last,?_,?_,log.tags,?_⟩
  · intro t ht;exact log.service _ (by omega)
  · intro i ik t ht;exact log.arrivals i ik _ (by omega)
  · intro q qh a ha;exact log.job q qh a (by omega)

theorem served_at (ok : Intervals e d N L) (size : Sizes k L b h H J c)
    (log : Report s e d tick T N h J p c cap) (asc : Asc tick) (endT : tick (p*J)≤N)
    (ip : 0<i) (ik : i<k) (qh : q≤h) (can : H≤(k-(i+1))*2^q) :
    ∃ x, x≤p*J ∧ p*J≤x+fresh h q ∧
      ∀ j, j<tick x → Region s i (d j) → d j≤atTime e d (tick (p*J)) j ∨ j<tick 0 := by
  rcases deadline size.large qh p with soon|⟨a,started,complete,len⟩
  · exact ⟨0,Nat.zero_le _,by omega,fun j u _ => Or.inr u⟩
  have work := scheduled size.large qh asc (log.job _ qh) log.service started complete
    log.tags (fun i hi => log.entry _ (Nat.lt_of_lt_of_le hi endT))
  have right := edge_end size.large qh asc complete
  have lim := Nat.le_trans size.pay (Nat.mul_le_mul_right c can)
  rw [Nat.mul_assoc] at lim
  have low := offset_end size.large qh
  have t := width_pos h J q
  have le := Nat.mul_le_mul_right J (show a+1≤p by omega)
  rw [Nat.succ_mul] at le
  refine ⟨a*J+offset h J q,by omega,len,?_⟩
  intro j lt reg
  exact Or.inl (session_done work size.pos ik lim ip (Nat.le_trans size.kH size.high)
    size.long reg lt ok log.sep right endT)

theorem total_step (f : Dest) (lo : a≤t) (hi : t≤j) :
    span a (j-a) f = span a (t-a) f + span t (j-t) f := by
  rw [show j-a=t-a+(j-t) by omega,span_sum, Nat.add_sub_of_le lo]

theorem allotted (f : Dest) (asc : Asc tick)
    (per : ∀ t, t<p → span (tick t) (tick (t+1)-tick t) f≤cap)
    (ap : a≤p) :
    span (tick a) (tick p-tick a) f≤(p-a)*cap := by
  induction p with
  | zero =>
    rw [show a=0 by omega]
    simp [span,total]
  | succ p ih =>
    by_cases last : a=p+1
    · rw [last];simp [span,total]
    have le : a≤p := by omega
    have one := per p (by omega)
    have prev := ih (fun t h => per _ (by omega)) le
    rw [total_step _ (asc _ _ le) (asc _ _ (Nat.le_succ p)),
      show p.succ-a=p-a+1 by omega,Nat.succ_mul]
    exact Nat.add_le_add prev one

theorem internal (ok : Intervals e d N L) (size : Sizes k L b h H J c)
    (log : Report s e d tick T N h J p c cap) (asc : Asc tick) (zero : tick 0=0)
    (endT : tick (p*J)≤N) (ip : 0<i) (ik : i<k) (qh : q≤h)
    (can : H≤(k-(i+1))*2^q) :
    total (tick (p*J)) (pending s e d (tick (p*J)) i)≤fresh h q*cap := by
  obtain ⟨x,le,high,prev⟩ := served_at ok size log asc endT ip ik qh can
  have lo := asc _ _ le
  let f := pending s e d (tick (p*J)) i
  have free : total (tick x) f=0 := by
    refine Eq.trans (total_change _ ?_) (zero_total _)
    intro j hj
    dsimp only [f,pending]
    split
    · rename_i u
      have endJ := prev j hj ⟨ik,u⟩
      rw [due,if_neg (by omega)]
    rfl
  have bound := allotted _ asc (log.arrivals i ik) le
  have point : span (tick x) (tick (p*J)-tick x) f ≤
      span (tick x) (tick (p*J)-tick x) (targets s d i) := by
    apply span_le
    intro j _ _
    dsimp only [f,pending,targets,due]
    split
    · split <;> omega
    omega
  have all := prefix_total (tick x) (tick (p*J)-tick x) f
  rw [Nat.add_sub_of_le lo,free,Nat.zero_add] at all
  change total _ f ≤ _
  rw [all]
  exact Nat.le_trans point (Nat.le_trans bound (Nat.mul_le_mul_right _ (by omega)))

#print axioms internal
end RatedLine.Cross
