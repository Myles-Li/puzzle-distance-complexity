-- 两组任意三文字公式的不可满足数比较，映射到一步是否改善最短距离。
import LoopNeighbor
namespace LoopLock.Compare
open LoopLock.SumGraph LoopLock.Sharp Step
open LoopLock.SAT (Raw Three RawSat)

def countN (xs : List Raw) := side (stack xs).vs 4 + 2
def countP (xs : List Raw) := graphBoard (countN xs) (stack xs).vs (stack xs).es 4

def left (xs : List Raw) := plus pivot (stack xs)
def cv (xs ys : List Raw) := points (left xs) (stack ys)
def ce (xs ys : List Raw) := lines (left xs) (stack ys)
def cap (xs ys : List Raw) := (cv xs ys).length+2
def n (xs ys : List Raw) := side (cv xs ys) (cap xs ys)+2
def board (xs ys : List Raw) := graphBoard (n xs ys) (cv xs ys) (ce xs ys) (cap xs ys)
def col (xs ys : List Raw) := privateCol (slots (cv xs ys) (ce xs ys) (cap xs ys)) marker
def step (xs ys : List Raw) := V (col xs ys) true
def next (xs ys : List Raw) := after (n xs ys) (board xs ys) (step xs ys)

variable {xs ys : List Raw}

theorem count_reachable (p : Proper xs) : Reachable (countN xs) (countP xs) :=
  graph_reachable (profile p).valid.graph (by unfold countN; omega)

theorem exact_count (p : Proper xs) :
    (distance (countN xs) (countP xs) (count_reachable p) : Int)=
      10*((stack xs).vs.length : Int)+2*(xs.length : Int)+2*(uCount xs : Int) := by
  have t := graph_distance (profile p).valid.graph (n:=countN xs) (by unfold countN; omega)
  rw [(profile p).cost] at t
  unfold countP
  omega

theorem count_size (p : Proper xs) :
    3≤countN xs ∧ countN xs≤1296*(size xs : Int)+3 := by
  have := stack_size p
  unfold countN side
  omega

theorem left_ok (p : Proper xs) : Valid (left xs) := pivotOk.plusOk (profile p).valid

theorem cmp_ok (p : Proper xs) (q : Proper ys) : Graph (cv xs ys) (ce xs ys) (cap xs ys) :=
  joined_graph (left_ok p) (profile q).valid

theorem marker_mem (xs ys : List Raw) : marker ∈ cv xs ys := by
  rw [cv,left,pivot_points]
  exact List.mem_cons_self _ _

theorem marker_slot (p : Proper xs) (q : Proper ys) :
    (marker,marker) ∈ slots (cv xs ys) (ce xs ys) (cap xs ys) :=
  private_mem (marker_mem xs ys) (reserve_port (left_ok p) (profile q).valid)

theorem cmp_length (xs ys : List Raw) : (cv xs ys).length =
    2+(stack xs).vs.length+(stack ys).vs.length := by
  rw [cv,points,union_length,left,plus,union_length]
  rfl

theorem cmp_pair (xs ys : List Raw) : 2≤(cv xs ys).length := by rw [cmp_length]; omega

theorem cmp_short (xs ys : List Raw) : side (cv xs ys) (cap xs ys)+1<n xs ys := by
  unfold n; omega

theorem cmp_side (xs ys : List Raw) : side (cv xs ys) (cap xs ys)≤n xs ys := by
  unfold n; omega

theorem cmp_positive (xs ys : List Raw) : 0<n xs ys := (side_size (cmp_side xs ys)).1

def maxM (l : Nat) := 2+108*l
def maxN (l : Nat) := 3*(maxM l*(maxM l+2))+3

theorem cmp_size (p : Proper xs) (q : Proper ys) :
    (n xs ys).toNat≤maxN (size xs+size ys) := by
  have l := stack_size p
  have r := stack_size q
  have m : (cv xs ys).length≤maxM (size xs+size ys) := by
    rw [cmp_length,maxM]; omega
  have c := Nat.mul_le_mul m (Nat.add_le_add_right m 2)
  have z := Int.toNat_of_nonneg (Int.le_of_lt (cmp_positive xs ys))
  unfold n side cap at z
  unfold n side cap maxN
  omega

theorem cmp_reachable (p : Proper xs) (q : Proper ys) : Reachable (n xs ys) (board xs ys) :=
  graph_reachable (cmp_ok p q) (cmp_side _ _)

theorem cmp_perm (p : Proper xs) (q : Proper ys) : BoardPerm (n xs ys) (board xs ys) :=
  graph_perm (cmp_ok p q) (cmp_side _ _)

theorem cmp_legal (p : Proper xs) (q : Proper ys) : Legal (n xs ys) [step xs ys] :=
  down_legal (private_valid (columns_fit (cmp_ok p q) (cmp_side _ _)) (marker_slot p q))

theorem next_reachable (p : Proper xs) (q : Proper ys) : Reachable (n xs ys) (next xs ys) :=
  after_reachable (cmp_reachable p q) (cmp_legal p q)

theorem next_perm (p : Proper xs) (q : Proper ys) : BoardPerm (n xs ys) (next xs ys) :=
  after_perm (cmp_perm p q) (cmp_reachable p q) (cmp_positive _ _)

theorem cmp_pc (p : Proper xs) (q : Proper ys) :
    pc (cv xs ys) (ce xs ys)=xs.length+ys.length+max (uCount xs+1) (uCount ys) :=
  pivot_value (profile p) (profile q)

theorem cmp_exact (p : Proper xs) (q : Proper ys) :
    (distance (n xs ys) (board xs ys) (cmp_reachable p q) : Int)=
      (3*(cap xs ys : Int)-2)*((cv xs ys).length : Int)+
      2*((xs.length+ys.length+max (uCount xs+1) (uCount ys) : Nat):Int) := by
  have t := graph_distance (cmp_ok p q) (cmp_side _ _)
  rw [cmp_pc p q] at t
  exact t

theorem cmp_first (p : Proper xs) (q : Proper ys) :
    starts (n xs ys) (board xs ys) (step xs ys) ↔ uCount ys ≤ uCount xs := by
  exact (private_first (cmp_ok p q) (cmp_short _ _) (cmp_pair _ _) (marker_slot p q)).trans
    (comparator (profile p) (profile q))

theorem cmp_adjacent (p : Proper xs) (q : Proper ys) :
    let d := distance (n xs ys) (board xs ys) (cmp_reachable p q)
    let k := distance (n xs ys) (next xs ys) (next_reachable p q)
    (k+1=d ↔ uCount ys≤uCount xs) ∧ (k=d+1 ↔ uCount xs<uCount ys) := by
  have t := exact_jump (cmp_ok p q) (cmp_short _ _) (cmp_pair _ _) (marker_slot p q)
    (cmp_reachable p q) (cmp_legal p q)
  have e : GoodFirst (cv xs ys) (ce xs ys) marker ↔ uCount ys≤uCount xs :=
    comparator (profile p) (profile q)
  dsimp only at t ⊢
  rw [e] at t
  unfold next board step col
  omega

#print axioms exact_count
#print axioms count_size
#print axioms cmp_size
#print axioms cmp_exact
#print axioms cmp_first
#print axioms cmp_adjacent
end LoopLock.Compare
