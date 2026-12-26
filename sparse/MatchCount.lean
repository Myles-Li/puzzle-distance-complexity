-- 从原始保护计数推出任意连续小段的实际覆盖次数。横线可按真实时刻倒读。
import sparse.MatchTour
import sparse.BatchSchedule
namespace MultiMatch
open SharedLine Freight RatedLine
variable {M N A w k K i j z r m x : Nat} {a b : Perm M} {T U : Tree M k}

def restrict (A w : Nat) (f : Nat → Nat) (i : Nat) :=
  if A≤i ∧ i<A+w then f i else 0

theorem truncate (f : Nat → Nat) (endFrame : A+w≤M) :
    total M (restrict A w f)=span A w f := by
  have prior : total A (restrict A w f)=0 := by
    refine Eq.trans (total_change _ ?_) (zero_total _)
    intro i hi;rw [restrict,if_neg (by omega)]
  have last : total (M-(A+w)) (fun i => restrict A w f (A+w+i))=0 := by
    refine Eq.trans (total_change _ ?_) (zero_total _)
    intro i _;rw [restrict,if_neg (by omega)]
  rw [show M=A+w+(M-(A+w)) by omega,prefix_total,last,Nat.add_zero,prefix_total,prior,Nat.zero_add]
  apply total_change
  intro i hi;rw [restrict,if_pos (by omega)]

def mirror (N j : Nat) := if j<N then N-1-j else j

theorem twice (N j : Nat) : mirror N (mirror N j)=j := by
  by_cases h : j<N
  · simp [mirror,h,show N-1-j<N by omega];omega
  simp [mirror,h]

def reversed (le : N≤M) : Perm M where
  get := mirror N
  valid := by intro i hi;unfold mirror;split <;>omega
  sep := by
    intro i j _ _ eq
    simpa only [twice] using congrArg (mirror N) eq
  full := by
    intro i hi
    exact ⟨mirror N i,by unfold mirror;split <;>omega,twice N i⟩

variable {s : Stops T U K} {q : Manifest s a b}

theorem forward_lower (q : Manifest s a b) (p : Paired T U a b)
    (e : Linked T U) (order : Perm M) (h : A+w≤M)
    (labels raw : Nat → Nat)
    (pin : ∀ x, x<M → 0<labels x → T.pin x=true)
    (on : ∀ i, i<M → 0<labels (q.cargo (order i)) →
      T.label k (q.cargo (order i))=T.seat k (q.starts (order i)) →
      U.label k (q.cargo (order i))=U.seat k (q.ends (order i)) →
      A≤i ∧ i<A+w ∧ labels (q.cargo (order i))≤raw i) :
    total M labels ≤ span A w raw := by
  rw [←q.cargo.total_eq,←order.total_eq,←truncate raw h]
  apply total_mono
  intro i hi
  by_cases yes : 0<labels (q.cargo (order i))
  · have l := order.valid _ hi
    obtain ⟨left,right⟩ := q.guarded p _ l (pin _ (q.cargo.valid _ l) yes) e
    obtain ⟨u,v,bound⟩ := on i hi yes left right
    rw [restrict,if_pos (And.intro u v)]
    exact bound
  exact Nat.le_trans (Nat.le_of_not_gt yes) (Nat.zero_le _)

theorem forward_upper (order : Perm M) (h : A+w≤M)
    (seats raw : Nat → Nat)
    (on : ∀ i, A≤i → i<A+w → raw i≤seats (order i)) :
    span A w raw ≤ total M seats := by
  rw [←order.total_eq,←truncate raw h]
  apply total_mono
  intro i _
  unfold restrict
  split
  · rename_i p;exact on _ p.1 p.2
  exact Nat.zero_le _

variable {h H J L c cap m' b' : Nat} {e : Spec} {d : TimedDrain.Dest}
    {g : System m' h L b'}

-- 两类直接计数，可由一个微箱在本小段内的发车数或收车数、受保护原始命中数给出。
structure Traffic (q : Manifest s a b) (order : Perm M) (g : System m' h L b')
    (e : Spec) (d : TimedDrain.Dest) (N A J w c cap : Nat) : Prop where
  bound : A+J*w≤M
  barrier : ∀ r, r<m' → Barrier e d N (g.line r).left
  starts : ∀ r, r<m' → ∀ j, A≤j → j<A+J*w →
    (g.line r).first≤d j → (g.line r).first≤e j
  target : ∀ j, A≤j → j<A+J*w → ∃ t i, t<m' ∧ i<h ∧ d j=(g.line t).dest i
  boxes : ∀ r, r<m' → ∀ i, i<h → ∀ t, t<J → ∃ seats : Nat → Nat,
    total M seats≤cap ∧
    (∀ j, A+t*w≤j → j<A+t*w+w → arrive d ((g.line r).dest i) j ≤ seats (q.starts (order j)) ∨
      arrive d ((g.line r).dest i) j ≤ seats (q.ends (order j)))
  loads : ∀ r, r<m' → ∀ i y, i<y → y<h → ∀ t, t<J → ∃ labels : Nat → Nat,
    c≤total M labels ∧ (∀ x, x<M → 0<labels x → T.pin x=true) ∧
    (∀ j, j<M → 0<labels (q.cargo (order j)) →
      T.label k (q.cargo (order j))=T.seat k (q.starts (order j)) →
      U.label k (q.cargo (order j))=U.seat k (q.ends (order j)) →
      A+t*w≤j ∧ j<A+t*w+w ∧ labels (q.cargo (order j)) ≤ flight (g.line r) e d i y j)

theorem Traffic.forecast {order : Perm M} (x : Traffic q order g e d N A J w c cap)
    (p : Paired T U a b) (u : Linked T U) :
    SupplyGrid g e d N A J w c (2*cap) := by
  have len (t : Nat) (ht : t<J) : A+t*w+w≤M := by
    have q := Nat.mul_le_mul_right w (show t+1≤J from ht)
    rw [Nat.succ_mul] at q
    have b := x.bound
    omega
  refine ⟨?_,x.target⟩
  intro r hr
  refine ⟨x.barrier r hr,x.starts r hr,?_,?_⟩
  · intro t ht i y iy yh
    obtain ⟨labels,large,pin,seen⟩ := x.loads r hr i y iy yh t ht
    exact Nat.le_trans large (forward_lower q p u order (len _ ht) _ _ pin seen)
  · intro i ih t ht
    obtain ⟨seats,limit,cover⟩ := x.boxes r hr i ih t ht
    let raw := fun j => seats (q.starts (order j)) + seats (q.ends (order j))
    have good : span (A+t*w) w (arrive d ((g.line r).dest i)) ≤ span (A+t*w) w raw := by
      apply span_le
      intro j jl jh
      dsimp only [raw]
      rcases cover j jl jh with h|h <;>omega
    refine Nat.le_trans good ?_
    dsimp only [raw]
    rw [span_add,Nat.two_mul]
    exact Nat.add_le_add
      (Nat.le_trans (forward_upper (join q.starts order) (len t ht) seats _ (fun _ _ _ => Nat.le_refl _)) limit)
      (Nat.le_trans (forward_upper (join q.ends order) (len t ht) seats _ (fun _ _ _ => Nat.le_refl _)) limit)

#print axioms Traffic.forecast
end MultiMatch
