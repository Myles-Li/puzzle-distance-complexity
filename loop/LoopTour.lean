-- 一个点序划成连续路径时的最少段数，及其与竖步费用的精确联系。
import LoopRoute
namespace LoopLock

def gap (es : List Slot) (u v : Int) : Nat := if adjacent es u v then 0 else 1

def breaksFrom (es : List Slot) (u : Int) : List Int → Nat
  | [] => 0
  | v::vs => gap es u v + breaksFrom es v vs

def pieces (es : List Slot) : List Int → Nat
  | [] => 0
  | v::vs => 1 + breaksFrom es v vs

def chain (es : List Slot) (u : Int) : List Int → Prop
  | [] => True
  | v::vs => adjacent es u v ∧ chain es v vs

def path (es : List Slot) : List Int → Prop
  | [] => False
  | v::vs => chain es v vs

def Hamiltonian (vs : List Int) (es : List Slot) : Prop :=
  ∃ pi, Order vs pi ∧ path es pi

theorem gap_weight (es : List Slot) (u v : Int) :
    edgeWeight es u v + (gap es u v : Int) = 1 := by
  by_cases h : adjacent es u v <;> simp [edgeWeight,gap,h]

theorem gap_le (es : List Slot) (u v : Int) : gap es u v ≤ 1 := by
  unfold gap; split <;> decide

theorem breaks_le (es : List Slot) (u : Int) (pi : List Int) :
    breaksFrom es u pi ≤ pi.length := by
  induction pi generalizing u with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [breaksFrom,List.length_cons]
    have h := gap_le es u v
    have e := ih v
    omega

theorem pieces_le (es : List Slot) (pi : List Int) :
    pieces es pi ≤ pi.length := by
  cases pi with
  | nil => exact Nat.le_refl _
  | cons v vs =>
    simp only [pieces,List.length_cons]
    have h := breaks_le es v vs
    omega

theorem pieces_pos {pi : List Int} (nonempty : 0 < pi.length) (es : List Slot) :
    0 < pieces es pi := by
  cases pi with
  | nil => simp at nonempty
  | cons v vs => simp only [pieces]; omega

theorem breaks_zero (es : List Slot) (u : Int) (pi : List Int) :
    breaksFrom es u pi = 0 ↔ chain es u pi := by
  induction pi generalizing u with
  | nil => simp [breaksFrom,chain]
  | cons v vs ih =>
    by_cases h : adjacent es u v
    · simp [breaksFrom,chain,gap,h,ih]
    · simp [breaksFrom,chain,gap,h]; omega

theorem pieces_one (es : List Slot) (pi : List Int) :
    pieces es pi = 1 ↔ path es pi := by
  cases pi with
  | nil => simp [pieces,path]
  | cons u us =>
    simp only [pieces,path,←breaks_zero]
    omega

theorem travel_from {n : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n)
    {u : Int} {pi : List Int} (diff : distinct (u::pi))
    (sub : ∀ i, i ∈ u::pi → i ∈ vs) :
    travel n (vec n (slots vs es cap)) (vec n (slots vs es cap) u) pi =
      (cap : Int)+2*((pi.length*cap : Nat) : Int)-
      2*(pi.length : Int)+2*(breaksFrom es u pi : Int) := by
  induction pi generalizing u with
  | nil =>
    rw [travel_nil,vec_weight ge,slots_degree g (sub _ (List.mem_cons_self _ _))]
    simp [breaksFrom]
  | cons v pi ih =>
    have hv : ∀ i, i ∈ v::pi → i ∈ vs := fun i h => sub i (List.mem_cons.mpr (Or.inr h))
    have hu := sub _ (List.mem_cons_self _ _)
    have ne : u ≠ v := by
      intro e
      exact diff.1 (List.mem_cons.mpr (Or.inl e))
    have m := hv _ (List.mem_cons_self _ _)
    have b := gap_weight es u v
    rw [travel_cons,vec_distance g ge hu m ne,ih diff.2 hv,
        List.length_cons,Nat.succ_mul,breaksFrom]
    omega

theorem travel_order {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n)
    (ord : Order vs pi) :
    travel n (vec n (slots vs es cap)) zeroVec pi =
      2*((vs.length*cap : Nat) : Int)-2*(vs.length : Int)+2*(pieces es pi : Int) := by
  rw [←ord.len g.points]
  cases pi with
  | nil =>
    rw [travel_nil]
    have z : norm 0 = 0 := by decide
    simp [weight,zeroVec,pieces,z,total_zero]
  | cons v pi =>
    have sub := fun i => (ord.members i).mp
    have hv := sub _ (List.mem_cons_self _ _)
    rw [travel_cons,delta_zero,vec_weight ge,slots_degree g hv,
        travel_from g ge ord.diff sub,List.length_cons,Nat.succ_mul]
    simp only [pieces]
    omega

-- 编码长度 3mΔ−2m+2p。保留整数形式，避免把自然数截断减法混入等式。
def charge (m cap p : Nat) : Int :=
  3*((m*cap : Nat) : Int)-2*(m : Int)+2*(p : Int)

theorem charge_factor (m cap p : Nat) :
    charge m cap p = (3*(cap : Int)-2)*(m : Int)+2*(p : Int) := by
  rw [charge,Int.ofNat_mul,Int.sub_mul,Int.mul_assoc,Int.mul_comm (cap : Int)]

theorem order_cost {n : Int} {vs pi : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (ge : ((slots vs es cap).length : Int) ≤ n)
    (ord : Order vs pi) :
    (((marks 0 (vs.length*cap)).length : Int) +
      travel n (vec n (slots vs es cap)) zeroVec pi)
    = charge vs.length cap (pieces es pi) := by
  rw [marks_size,travel_order g ge ord,charge]
  omega

#print axioms order_cost
#print axioms charge_factor
#print axioms pieces_one
end LoopLock
