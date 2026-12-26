-- 从每次滑步的实际费率，按被调用槽归并费用。
import sparse.RatedRoute
namespace Rated
open SlideCore RatedLine SharedLine.Spot TimedDrain
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse
  zero_total transpose one_cell swapSlots)
open SlideNet (gapCross nCross stepPrice straight)

variable {n N H V t m : Nat} {safe : Cell → Prop}
  {sh sv s : Spec} {dh dv d : Nat → Nat} {G : Nat → Stage} {extra : Nat → Nat}
  {A B C D : Board} {p q : Cell} {F : Nat → Cell}

theorem assigned (S : Rate) (ht : t<N) (i : Nat) :
    charge S s d t i ≤ total N (fun q => if i=d q then S t q * pay s d q t else 0) := by
  cases e : plan s d t i with
  | none => simp only [charge,e,Nat.zero_le]
  | some q =>
    obtain ⟨_,_,old,loc⟩ := pull_legal e
    have p := Freight.value_below (F:=fun q => if i=d q then S t q * pay s d q t else 0)
      q (show q<N by omega)
    simpa only [charge,e,pay,loc,if_true,Nat.mul_one] using p

theorem summed (S : Rate) (ht : t<N) (e : Nat) :
    total e (charge S s d t) ≤ total N (fun q => S t q * pay s d q t) := by
  have h := total_mono e (f:=charge S s d t) (fun i _ => assigned S ht i)
  rw [transpose e N (fun i q => if i=d q then S t q * pay s d q t else 0)] at h
  refine Nat.le_trans h ?_
  apply total_mono
  intro q _
  have z : (fun i => if i=d q then S t q * pay s d q t else 0) =
      (fun i => S t q * pay s d q t * (if i=d q then 1 else 0)) := by
    funext i
    split <;> simp
  rw [z,total_mul,one_cell]
  split <;> simp

theorem unit_bill (K : Nat) (S : Rate) (s : Spec) (d : Dest) (m : Map) (t i : Nat) :
    (if i<s t then 0 else stepPrice K (charge S s d t i)
      (project m i) (project m (i+1)) (feed m s d t i)) ≤
    (if i<s t then 0 else 1) + (K*10)*gapCross (project m) (s t) i +
      K*charge S s d t i := by
  by_cases a : i<s t
  · rw [if_pos a];exact Nat.zero_le _
  simp only [stepPrice,gapCross,if_neg a]
  have nn := Nat.zero_le (K*charge S s d t i)
  split <;> split <;> simp <;> omega

noncomputable def overhead (N : Nat) (S : Rate) (s : Spec) (d : Dest) (m : Map) (t : Nat) :=
  S t t + 10*nCross (project m) (s t) (d t) +
  total N (fun q => S t q * pay s d q t)

theorem single (K : Nat) (S : Rate) (s : Spec) (d : Dest) (m : Map) (ht : t<N) :
    bankPrice K S s d m t ≤ d t-s t + K*overhead N S s d m t := by
  have h := total_mono (d t) (f:=fun i => if i<s t then 0 else stepPrice K (charge S s d t i)
      (project m i) (project m (i+1)) (feed m s d t i))
    (g := fun i => (if i<s t then 0 else 1) + (K*10)*gapCross (project m) (s t) i +
      K*charge S s d t i) (fun i _ => unit_bill K S s d m t i)
  rw [total_add,total_add,total_mul,total_mul,SharedLine.interval_length] at h
  have k := Nat.mul_le_mul_left K (summed (s:=s) (d:=d) S ht (d t))
  change partialCost K (charge S s d t) (project m) (feed m s d t) (s t) (d t) ≤
    d t-s t + (K*10)*nCross (project m) (s t) (d t) + K*total (d t) (charge S s d t) at h
  unfold bankPrice overhead
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc K 10]
  omega

noncomputable def hcost (N : Nat) (G : Nat → Stage) (sh : Spec) (dh : Dest) (a : Nat) :=
  overhead N (G (N-1-a)).hfee sh dh (G (N-1-a)).h a
noncomputable def vcost (N : Nat) (G : Nat → Stage) (sv : Spec) (dv : Dest) (t : Nat) :=
  overhead N (G t).vfee sv dv (G t).v t

theorem event_estimate (K : Nat) (G : Nat → Stage) (ht : t<N) :
    eventCost K N sh dh sv dv (G t) t ≤ straight N sh dh sv dv t +
       K*(vcost N G sv dv t + hcost N G sh dh (N-1-t) + (G t).bend) := by
  have h := single K (G t).hfee sh dh (G t).h (show N-1-t<N by omega)
  have v := single K (G t).vfee sv dv (G t).v ht
  unfold eventCost straight vcost hcost
  rw [show N-1-(N-1-t)=t by omega,Nat.mul_add,Nat.mul_add]
  omega

theorem trip_estimate (N : Nat) (sh : Spec) (dh : Dest) (sv : Spec) (dv : Dest)
    (G : Nat → Stage) (extra : Nat → Nat) :
    workPrice N G sh dh sv dv extra ≤ total N (straight N sh dh sv dv) +
      2992*(total N (vcost N G sv dv) + total N (hcost N G sh dh) + total N (fun t => (G t).bend)) + total N extra := by
  have u := total_mono N
    (f:=fun t => eventCost 2992 N sh dh sv dv (G t) t)
    (g:=fun t => straight N sh dh sv dv t + 2992*(vcost N G sv dv t + hcost N G sh dh (N-1-t) + (G t).bend))
    (fun _ hi => event_estimate 2992 G hi)
  rw [total_add,total_mul,total_add,total_add,total_reverse N (hcost N G sh dh)] at u
  rw [workPrice,total_add]
  exact Nat.add_le_add_right u _

#print axioms trip_estimate
end Rated
