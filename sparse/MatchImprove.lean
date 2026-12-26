-- 最优者不能留下一对可互补的失配。被保护的请求在所在叶节点有空位时必须优先。
import sparse.MatchTree
namespace MultiMatch
open SharedLine Freight
variable {M k i j x y t u v : Nat} {a : Perm M} {T : Tree M k}

theorem miss_one (T : Tree M k) (a : Perm M) (i t : Nat) : miss T a i t ≤ 1 := by
  unfold miss;split <;> omega

theorem no_cost (jk : j≤k) (hx : x<M) (b : Perm M)
    (xx : T.label j x≠T.seat j (a x)) : bonus T b x ≤ bonus T a x := by
  unfold bonus
  rw [below jk jk (Nat.le_refl _) hx xx]
  split
  · exact miss_one _ _ _ _
  exact Nat.le_refl _

theorem Best.exchange (w : Best T a) (hx : x<M) (hy : y<M) (ne : x≠y) :
    total (k+1) (fun i => miss T a i x + miss T a i y) + bonus T a x + bonus T a y ≤
      total (k+1) (fun i => miss T (switched a hx hy) i x + miss T (switched a hx hy) i y) +
        bonus T (switched a hx hy) x + bonus T (switched a hx hy) y := by
  have v := w.switch hx hy ne
  unfold loss at v
  rw [total_add,total_add]
  omega

theorem Best.improve (w : Best T a) (hx : x<M) (hy : y<M) (jk : j≤k)
    (xx : T.label j x≠T.seat j (a x)) (xy : T.label j x=T.seat j (a y)) :
    T.label j y=T.seat j (a y) := by
  apply Classical.byContradiction
  intro yy
  have ne : x≠y := by intro e;subst y;exact xx xy
  let b := switched a hx hy
  have gain : total (k+1) (fun i => miss T b i x + miss T b i y + (if i=j then 1 else 0)) ≤
      total (k+1) (fun i => miss T a i x + miss T a i y) := by
    apply total_mono
    intro i hi
    have ok : i≤k := by omega
    by_cases lt : i<j
    · rw [if_neg (Nat.ne_of_lt lt),Nat.add_zero]
      exact above jk (Nat.le_of_lt lt) hx hy xy
    rw [below jk (by omega) ok hx xx,below jk (by omega) ok hy yy]
    have one := miss_one T b i y
    by_cases eq : i=j
    · subst i
      have zero : miss T b j x=0 := leaves _ _ hx hy xy
      rw [zero,if_pos rfl];omega
    have u := miss_one T b i x
    rw [if_neg eq];omega
  rw [total_add,one_cell,if_pos (show j<k+1 by omega)] at gain
  have l := no_cost jk hx b xx
  have r := no_cost jk hy b yy
  have z := w.exchange hx hy ne
  change _ ≤ total (k+1) (fun i => miss T b i x + miss T b i y) + bonus T b x + bonus T b y at z
  omega

theorem Best.displace (w : Best T a) (hx : x<M) (hy : y<M)
    (pin : T.pin x=true) (xx : T.label k x≠T.seat k (a x)) (xy : T.label k x=T.seat k (a y)) :
    T.pin y=true := by
  apply Classical.byContradiction
  intro yp
  have ne : x≠y := by intro e;subst y;exact xx xy
  let b := switched a hx hy
  have good : total (k+1) (fun i => miss T b i x + miss T b i y) ≤
      total (k+1) (fun i => miss T a i x + miss T a i y) :=
    total_mono _ (fun i hi => above (Nat.le_refl _) (by omega) hx hy xy)
  have z := w.exchange hx hy ne
  change _ ≤ total (k+1) (fun i => miss T b i x + miss T b i y) + bonus T b x + bonus T b y at z
  have zero : miss T b k x=0 := leaves _ _ hx hy xy
  have one : miss T a k x=1 := if_neg xx
  simp only [bonus,if_pos pin,if_neg yp,one,zero] at z
  omega

def request (T : Tree M k) (i z x : Nat) := if T.label i x=z then 1 else 0
def places (T : Tree M k) (i z x : Nat) := if T.seat i x=z then 1 else 0
def locked (T : Tree M k) (z x : Nat) := if T.pin x=true ∧ T.label k x=z then 1 else 0
def Capacity (T : Tree M k) := ∀ z, total M (locked T z) ≤ total M (places T k z)

theorem Best.keep (w : Best T a) (caps : Capacity T) (hx : x<M) (pin : T.pin x=true) :
    T.label k x=T.seat k (a x) := by
  apply Classical.byContradiction
  intro xx
  let z := T.label k x
  have p : total M (fun y => places T k z (a y) + (if y=x then 1 else 0)) ≤ total M (locked T z) := by
    apply total_mono
    intro y hy
    by_cases eq : y=x
    · subst y
      simp [places,z,locked,pin,Ne.symm xx]
    rw [if_neg eq,Nat.add_zero]
    by_cases hit : T.label k x=T.seat k (a y)
    · have yy := w.improve hx hy (Nat.le_refl _) xx hit
      have allow := w.displace hx hy pin xx hit
      simp [places,locked,z,hit,yy,allow]
    simp [places,z,Ne.symm hit]
  rw [total_add,one_cell,if_pos hx,a.total_eq] at p
  have z0 := caps z
  omega

#print axioms Best.improve
#print axioms Best.keep
end MultiMatch
