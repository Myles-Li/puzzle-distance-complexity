-- 把每个小段的起讫数转成整期末段税额，并从每个小段的供应下界接入所有清理链。
import sparse.BatchSheet
namespace RatedLine
open TimedDrain
open SharedLine (Barrier total total_const total_mono total_change total_mul)
variable {p k J H h D i q a w t u v m r y N L b c cap : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest} {T : Table}

def arrive (d : Dest) (y j : Nat) := if d j=y then 1 else 0

theorem group_sum (len : u+v≤J) (f : Dest) :
    span (a+u*w) (v*w) f = span u v (fun t => span (a+t*w) w f) := by
  induction v with
  | zero => simp [span,total]
  | succ v ih =>
    rw [Nat.succ_mul,span_sum,ih (by omega),show a+u*w+v*w=a+(u+v)*w by
      rw [Nat.add_assoc,Nat.add_mul]]
    rfl

theorem block_lower (f : Dest) (per : ∀ t, t<J → c≤span (a+t*w) w f) (len : u+v≤J) :
    v*c ≤ span (a+u*w) (v*w) f := by
  rw [group_sum len,←total_const]
  apply total_mono
  intro i hi
  exact per _ (by omega)

theorem block_upper (f : Dest) (per : ∀ t, t<J → span (a+t*w) w f≤cap) (len : u+v≤J) :
    span (a+u*w) (v*w) f ≤ v*cap := by
  rw [group_sum len,←total_const v cap]
  apply total_mono
  intro i hi
  exact per _ (by omega)

def bin (s : Strip k L b) (a J w : Nat) (left : Nat → Nat) (i : Nat) : Group :=
  ⟨s.dest i,s.dest i,clock a J w (left i),s.left⟩

theorem bin_contains (l : Nat → Nat) :
    (bin s a J w l i).contains y ↔ y=s.dest i := by
  simp only [bin,Group.contains];omega

theorem bin_total (l : Nat → Nat) (limit : l i≤J)
    (per : ∀ t, t<J → span (a+t*w) w (arrive d (s.dest i))≤cap) :
    span a (J*w) ((bin s a J w l i).tax d) ≤ l i*cap := by
  have eq : J*w = (J-l i)*w + (l i)*w := by rw [←Nat.add_mul,Nat.sub_add_cancel limit]
  rw [eq,span_sum]
  have first : span a ((J-l i)*w) ((bin s a J w l i).tax d) = 0 := by
    refine Eq.trans (total_change _ ?_) (SharedLine.zero_total _)
    intro j hj
    unfold Group.tax
    rw [if_neg (fun h => by
      have u : a+(J-l i)*w ≤ a+j := h.1
      omega)]
  rw [first,Nat.zero_add]
  refine Nat.le_trans (span_le ?_) (block_upper _ per (by omega))
  intro j _ _
  unfold Group.tax arrive
  split
  · rename_i z
    rw [if_pos ((bin_contains l).mp z.2)]
    omega
  exact Nat.zero_le _

structure Forecast (s : Strip k L b) (e : Spec) (d : Dest)
    (N a J w c cap : Nat) : Prop where
  barrier : Barrier e d N s.left
  starts : ∀ j, a≤j → j<a+J*w → s.first≤d j → s.first≤e j
  strict : ∀ t, t<J → Plenty s e d (a+t*w) w c
  ends : ∀ i, i<k → ∀ t, t<J → span (a+t*w) w (arrive d (s.dest i))≤cap

theorem Forecast.batch (f : Forecast s e d N a J w c cap)
    (r : Sheet e a J w h p T) (tags : Arranged T s h) (room : tail h p≤J) (qp : q<p) :
    Batch s e d T a (tick a J w h (q+1)) h (2^q*c) (2^q*w) := by
  refine ⟨tags,fun j j0 j1 => f.starts j j0 (Nat.lt_of_lt_of_le j1 (clock_high _ _ _ _)),
    r.window room qp,?_⟩
  intro t ht i j ij jk
  have endQ := Nat.le_trans (tail_le (q+1) qp) room
  have size : J-tail h (q+1) + t*2^q + 2^q ≤ J := by
    have count := Nat.mul_le_mul_right (2^q) (show t+1≤rounds h from ht)
    rw [Nat.succ_mul] at count
    have z := tail_step h q
    omega
  unfold tick clock
  rw [Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul]
  exact block_lower _ (fun u hu => f.strict _ hu i j ij jk) size

theorem Forecast.done (f : Forecast s e d N a J w c cap)
    (r : Sheet e a J w h p T) (tags : Arranged T s h) (room : tail h p≤J)
    (bpos : 0<b) (kh : k≤2^h) (rate : 6*b≤H*c) (v : DueTable k h H J p) (ik : i<k) :
    (bin s a J w v.left i).cert e d N L a (J*w) := by
  refine ⟨f.barrier,?_⟩
  intro j ja _ endMark has
  have lt : v.left i<J := by
    by_cases q : v.left i<J
    · exact q
    have eq : v.left i=J := Nat.le_antisymm (v.limited i ik) (by omega)
    simp only [bin,clock,eq,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at endMark
    omega
  have nz : 0<i := by
    by_cases eq : i=0
    · rw [eq,v.start] at lt;omega
    omega
  obtain ⟨q,qp,count,goal⟩ := v.chosen i ik lt
  have big := Nat.le_trans rate (Nat.mul_le_mul_right c goal)
  rw [Nat.mul_assoc] at big
  obtain ⟨time,le,path⟩ := to_goal (f.batch r tags room qp) bpos ik big nz kh
  rw [mark_step (Nat.le_trans (tail_le (q+1) qp) room)] at le
  refine ⟨time,Nat.le_trans le (clock_high _ _ _ _),?_⟩
  rw [(bin_contains v.left).mp has]
  simp only [bin,count]
  exact path

#print axioms Forecast.done
end RatedLine
