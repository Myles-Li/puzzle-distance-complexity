-- 分期搬线会改变另一坐标。按截点统计真正可能落在异期槽中的标签。
import sparse.RatedFlush
namespace RatedLine
open SharedLine (Spot total total_add total_mono total_const finite_inj swapSlots rot coord)
open SharedLine.Spot TimedDrain
variable {s : Spec} {d : Dest} {N L a b c t q j : Nat}

theorem frozen (h : Intervals s d N L) (_jt : j<t) (qt : q<t)
    (loc : pos s d t (slot j)=slot q) (parked : d j ≤ d q) :
    ∀ r, t+r≤N → pos s d (t+r) (slot j)=slot q := by
  intro r
  induction r with
  | zero => exact fun _ => loc
  | succ r ih =>
    intro endT
    have old := ih (by omega)
    have blocked : plan s d (t+r) (d q) ≠ some q := by
      intro hit
      obtain ⟨_,_,_,_,z,activeZ,spot,_⟩ := chosen hit
      have eq := Spot.slot.inj (pos_inj (h.ord (t+r) (by omega)) _ _ (spot.trans old.symm))
      subst z
      exact Nat.not_lt_of_ge parked activeZ.2.2
    rw [show t+(r+1)=t+r+1 by omega,advance]
    simp only [staged,old,swapSlots,if_neg blocked,rot,if_neg (show q≠t+r by omega)]

def inSlots (t : Nat) : Spot → Nat
  | slot q => if q<t then 1 else 0
  | wire _ => 0

def inWires : Spot → Nat
  | slot _ => 0
  | wire _ => 1

def index : Spot → Nat
  | slot q => q
  | wire x => x-1

noncomputable def outflow (s : Spec) (d : Dest) (N t j : Nat) :=
  1 - inSlots t (pos s d N (slot j))

noncomputable def inflow (s : Spec) (d : Dest) (N t j : Nat) :=
  inSlots t (pos s d N (slot j))

theorem in_total (h : Intervals s d N L) (t : Nat) :
    total N (inflow s d N t) ≤ t := by
  apply finite_inj N t _ (fun j => index (pos s d N (slot j)))
  · intro j _
    unfold inflow
    cases pos s d N (slot j) <;> simp [inSlots]
    split <;> omega
  · intro j _ hit
    unfold inflow at hit
    cases e : pos s d N (slot j) <;> simp [e,inSlots,index] at hit ⊢
    split at hit <;> omega
  intro i j _ _ hit1 hit2 eq
  unfold inflow at hit1 hit2
  cases e1 : pos s d N (slot i) <;> simp [e1,inSlots,index] at hit1 eq
  cases e2 : pos s d N (slot j) <;> simp [e2,inSlots,index] at hit2 eq
  exact Spot.slot.inj (pos_inj (h.ord _ (Nat.le_refl _)) _ _
    (e1.trans ((congrArg slot eq).trans e2.symm)))

theorem wire_total (h : Intervals s d N L) (ht : t≤N) :
    total t (fun j => inWires (pos s d t (slot j))) ≤ L := by
  apply finite_inj t L _ (fun j => index (pos s d t (slot j)))
  · intro j _
    cases pos s d t (slot j) <;> simp [inWires]
  · intro j hj hit
    have ok := Rated.pos_valid h (x:=slot j) (show j<N by omega) ht
    cases e : pos s d t (slot j) <;> simp [e,inWires,index,Rated.Valid] at hit ok ⊢
    omega
  intro i j hi hj hit1 hit2 eq
  have ok1 := Rated.pos_valid h (x:=slot i) (show i<N by omega) ht
  have ok2 := Rated.pos_valid h (x:=slot j) (show j<N by omega) ht
  cases e1 : pos s d t (slot i) <;> simp [e1,inWires,index,Rated.Valid] at hit1 ok1 eq
  cases e2 : pos s d t (slot j) <;> simp [e2,inWires,index,Rated.Valid] at hit2 ok2 eq
  exact Spot.slot.inj (pos_inj (h.ord _ ht) _ _
    (e1.trans ((congrArg wire (by omega)).trans e2.symm)))

theorem out_total (h : Intervals s d N L) (ht : t≤N) :
    total t (outflow s d N t) ≤ L + inventory s d t := by
  refine Nat.le_trans (m:=total t (fun j => inWires (pos s d t (slot j)) + due s d t j))
    (total_mono _ ?_) ?_
  · intro j jt
    cases e : pos s d t (slot j) with
    | wire x => simp [outflow,e,inWires];omega
    | slot q =>
      have qt : q<t := by
        by_cases hh : q<t
        · exact hh
        have eq := Spot.slot.inj (pos_inj (h.ord _ ht) _ _
          (e.trans (future_stays s d t q (by omega)).symm))
        omega
      by_cases go : d q < d j
      · simp [outflow,due,atTime,e,coord,go,inWires];omega
      have lock := frozen h jt qt e (by omega) (N-t) (by omega)
      rw [show t+(N-t)=N by omega] at lock
      simp [outflow,lock,inSlots,qt]
  · rw [total_add]
    exact Nat.add_le_add_right (wire_total h ht) _

theorem in_late (h : Intervals s d N L) (ab : a+b≤N) :
    span a b (inflow s d N a) ≤ L + inventory s d a := by
  have cap := Nat.le_trans (prefix_le _ ab) (in_total h a)
  rw [prefix_total] at cap
  have count : total a (inflow s d N a) + total a (outflow s d N a) = a := by
    rw [←total_add]
    refine Eq.trans (SharedLine.total_change _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one])
    intro j _
    unfold inflow outflow
    cases pos s d N (slot j) <;> simp [inSlots]
    split <;> omega
  have old := out_total h (show a≤N by omega)
  unfold span
  omega
end RatedLine

namespace RatedLine
open SharedLine (Spot total total_add total_mono)
open SharedLine.Spot TimedDrain
variable {s : Spec} {d stamp : Dest} {N L a b c t q j m r : Nat}
  {S : Rated.Rate} {cheap W stock : Nat} {recent exc : Dest}

def otherTime (stamp : Dest) (j : Nat) : Spot → Nat
  | slot q => if stamp j = stamp q then 0 else 1
  | wire _ => 1

noncomputable def misplaced (s : Spec) (d stamp : Dest) (N j : Nat) :=
  otherTime stamp j (pos s d N (slot j))

def SameStamp (stamp : Dest) (a b : Nat) :=
  ∀ j, a≤j → j<a+b → ∀ q, a≤q → q<a+b → stamp j=stamp q

theorem moving_fee (h : Intervals s d N L) (ab : a+b≤N) (same : SameStamp stamp a b) :
    span a b (misplaced s d stamp N) ≤
      (L + inventory s d a) + (L + inventory s d (a+b)) := by
  have point : span a b (misplaced s d stamp N) ≤
      span a b (fun j => inflow s d N a j + outflow s d N (a+b) j) := by
    apply span_le
    intro j ja jb
    unfold misplaced inflow outflow
    cases pos s d N (slot j) with
    | wire _ => simp [otherTime,inSlots]
    | slot q =>
      simp only [otherTime,inSlots]
      by_cases qa : q<a
      · rw [if_pos qa];split <;> omega
      by_cases qb : q<a+b
      · rw [if_pos (same _ ja jb _ (by omega) qb)];omega
      rw [if_neg qb];split <;> omega
  rw [span_add] at point
  have out := out_total h ab
  rw [prefix_total] at out
  exact Nat.le_trans point (Nat.add_le_add (in_late h ab)
    (Nat.le_trans (Nat.le_add_left _ _) out))

-- 仅由每一期的静态区间表、日期和时戳构成。
inductive Phased (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc stamp : Dest) (N L cheap W stock : Nat) : Nat → Nat → Prop where
  | nil : Phased s d S recent exc stamp N L cheap W stock 0 0
  | next {a b r : Nat} (prev : Phased s d S recent exc stamp N L cheap W stock a r)
      (ep : Check s d S recent exc N L cheap W stock a b) (ids : SameStamp stamp a b) :
      Phased s d S recent exc stamp N L cheap W stock (a+b) (r+1)

theorem Phased.dates (p : Phased s d S recent exc stamp N L cheap W stock a r) :
    Dates s d S recent exc N L cheap W stock a r := by
  induction p with
  | nil => exact .nil
  | next _ ep _ ih => exact .next ih ep

theorem misplaced_total (h : Intervals s d N L)
    (p : Phased s d S recent exc stamp N L cheap W stock N m) :
    total N (misplaced s d stamp N) ≤ m * (2*(L + m*stock)) := by
  suffices ∀ a r, Phased s d S recent exc stamp N L cheap W stock a r → a≤N → r≤m →
      inventory s d a ≤ r*stock ∧
      total a (misplaced s d stamp N) ≤ r * (2*(L + m*stock)) from
    (this N m p (Nat.le_refl _) (Nat.le_refl _)).2
  intro a r q
  induction q with
  | nil => intro _ _;simp [inventory,total]
  | @next a b r _ ep ids ih =>
    intro ab rm
    obtain ⟨prev,old⟩ := ih (by omega) (by omega)
    have now : inventory s d (a+b) ≤ (r+1)*stock := by
      rw [Nat.succ_mul]
      exact Nat.le_trans (add_inventory h ab) (Nat.add_le_add prev (new_inventory h ab ep.rooms))
    have v := Nat.mul_le_mul_right stock rm
    have u := Nat.mul_le_mul_right stock (show r≤m by omega)
    have fee := moving_fee h ab ids
    refine ⟨now,?_⟩
    rw [prefix_total,Nat.succ_mul]
    unfold span at fee
    omega

#print axioms misplaced_total
end RatedLine
