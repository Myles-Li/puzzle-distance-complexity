/-
SPDX-License-Identifier: MIT
抽象的归位换位将一块放回目标，另一块移去前者原位。
曼哈顿三角不等式保证总分不增。只有两次换位合成后才在真实滑块盘执行。
-/
import BasinMotion
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1100000
variable {n k : Nat} {x y : Normal n} {a b : XY} {i j : Number n}

theorem abstract_filled (ok : Filled n x) (ha : InBoard n a) (hb : InBoard n b) :
    Filled n (image (swap a b) x) := by
  refine ⟨⟨swap_valid ha hb ok.1.blank,fun i => swap_valid ha hb (ok.1.labeled i),
    fun i eq => ok.1.apart i (swap_inj.mp eq),
    fun i j same => ok.1.unique i j (swap_inj.mp same)⟩,?_⟩
  intro p hp notBlank
  have off : swap a b p≠x.2 := by
    intro eq
    apply notBlank
    change p=swap a b x.2
    rw [←eq,swap_twice]
  obtain ⟨i,here⟩ := ok.2 _ (swap_valid ha hb hp) off
  exact ⟨i,by simp only [image,here,swap_twice]⟩

theorem transfer_pair (f g : Number n → Nat) (ne : i≠j)
    (rest : ∀ v, v≠i → v≠j → f v=g v) :
    total ((labels n).map f)+g i+g j=total ((labels n).map g)+f i+f j := by
  let u := fun v => if v=i then g i else f v
  have first := Belt.transfer f u (labels n) (clean_labels n) i (complete_labels n i)
    (fun v h => by simp [u,h])
  have last := Belt.transfer u g (labels n) (clean_labels n) j (complete_labels n j)
    (fun v h => by
      by_cases eq : v=i
      · simp [u,eq]
      simp [u,eq,rest v eq h])
  have a : u i=g i := by simp [u]
  have b : u j=f j := by simp [u,Ne.symm ne]
  rw [a] at first
  rw [b] at last
  omega

theorem md_triangle (a b c : XY) : md a c≤md a b+md b c := by unfold md; omega
theorem md_symm (a b : XY) : md a b=md b a := by unfold md; omega

def repair (x : Normal n) (i : Number n) :=
  image (swap (x.1 i) ((rowGoal n).1 i)) x

theorem repair_hit (x : Normal n) (i : Number n) :
    (repair x i).1 i=(rowGoal n).1 i := by simp [repair,image,swap]

theorem repair_other (ok : Filled n x) (ne : j≠i)
    (away : x.1 j≠(rowGoal n).1 i) : (repair x i).1 j=x.1 j := by
  have d : x.1 j≠x.1 i := fun h => ne (ok.1.unique _ _ h)
  simp [repair,image,swap,d,away]


theorem repair_score (ok : Filled n x) (diff : x.1 i≠(rowGoal n).1 i)
    (occupied : x.1 j=(rowGoal n).1 i) : score n (repair x i)≤score n x := by
  have ne : i≠j := by intro eq; subst j; contradiction
  have moved : (repair x i).1 j=x.1 i := by
    simp [repair,image,swap,occupied,Ne.symm diff]
  have rest (v : Number n) (notI : v≠i) (notJ : v≠j) :
      weight (rowGoal n) x v=weight (rowGoal n) (repair x i) v := by
    have away : x.1 v≠(rowGoal n).1 i := fun e => notJ (ok.1.unique _ _ (e.trans occupied.symm))
    rw [weight,weight,repair_other ok notI away]
  have eq := transfer_pair (weight (rowGoal n) x) (weight (rowGoal n) (repair x i)) ne rest
  have zero : weight (rowGoal n) (repair x i) i=0 := by simp [weight,repair_hit,md]
  have bound : weight (rowGoal n) (repair x i) j ≤
      weight (rowGoal n) x i+weight (rowGoal n) x j := by
    unfold weight
    rw [moved,occupied,Nat.add_comm]
    exact md_triangle _ _ _
  unfold score manhattan
  omega

def support (x : Normal n) (l : List (Number n)) :=
  ∀ i, x.1 i≠(rowGoal n).1 i → i∈l

theorem repair_support (ok : Filled n x) (gt : Filled n (rowGoal n))
    {l : List (Number n)} (mem : support x l) (diff : x.1 i≠(rowGoal n).1 i) :
    support (repair x i) (remove i l) ∧ (remove i l).length<l.length := by
  refine ⟨?_,(remove_bound _ _).2 (mem i diff)⟩
  intro j wrong
  have ne : j≠i := by intro eq; subst j; exact wrong (repair_hit _ _)
  refine List.mem_filter.mpr ⟨mem j ?_,decide_eq_true ne⟩
  intro fixed
  have avoid : x.1 j≠(rowGoal n).1 i := by
    intro e
    exact ne (gt.1.unique _ _ (fixed.symm.trans e))
  exact wrong ((repair_other ok ne avoid).trans fixed)

structure Improvement (x y : Normal n) (l r : List (Number n)) : Prop where
  filled : Filled n y
  stay : y.2=x.2
  gain : score n y≤score n x
  small : support y r
  shorter : r.length<l.length
  form : ∃ a b, InBoard n a ∧ InBoard n b ∧ x.2≠a ∧ x.2≠b ∧ a≠b ∧ image (swap a b) x=y


theorem improve (size : 0<n) (ok : Filled n x) (blank : x.2=(rowGoal n).2)
    {l : List (Number n)} (mem : support x l) (unfinished : x≠rowGoal n) :
    ∃ y r, Improvement x y l r := by
  obtain ⟨i,diff⟩ : ∃ i, x.1 i≠(rowGoal n).1 i := by
    apply Classical.byContradiction
    intro impossible
    apply unfinished
    exact Prod.ext (funext (fun i => Classical.byContradiction (fun e => impossible ⟨i,e⟩))) blank
  have gt := goal_full size
  have off : (rowGoal n).1 i≠x.2 := by rw [blank]; exact gt.1.apart i
  obtain ⟨j,occupied⟩ := ok.2 _ (gt.1.labeled i) off
  have hi := ok.1.labeled i
  have hj := gt.1.labeled i
  have no := Ne.symm (ok.1.apart i)
  obtain ⟨covered,less⟩ := repair_support ok gt mem diff
  exact ⟨repair x i,_,abstract_filled ok hi hj,
    by simp [repair,image,swap,no,Ne.symm off],repair_score ok diff occupied,covered,less,
    _,_,hi,hj,no,Ne.symm off,diff,rfl⟩

theorem improve_pair (large : 5≤n) (ok : Filled n x) (blank : x.2=(rowGoal n).2)
    {l : List (Number n)} (mem : support x l) (unfinished : x≠rowGoal n)
    (sol : ∃ k, Walk (RealEdge n) x k (rowGoal n)) :
    ∃ y r j, Filled n y ∧ y.2=x.2 ∧ score n y≤score n x ∧ support y r ∧
      r.length+2≤l.length ∧ j≤5632*n ∧ Walk (RealEdge n) x j y := by
  obtain ⟨w,h,first⟩ := improve (by omega) ok blank mem unfinished
  obtain ⟨a,b,ha,hb,sa,sb,ab,turn⟩ := first.form
  have more : w≠rowGoal n := by
    intro done
    obtain ⟨k,walk⟩ := sol
    exact single_impossible ok (goal_full (by omega)) walk blank ha hb ab (turn.trans done)
  obtain ⟨y,r,last⟩ := improve (by omega) first.filled (first.stay.trans blank) first.small more
  obtain ⟨c,d,hc,hd,sc,sd,cd,turn'⟩ := last.form
  rw [first.stay] at sc sd
  obtain ⟨j,bound,run⟩ := pair_bound large ok ha hb hc hd sa sb sc sd ab cd
  change Walk (RealEdge n) x j (image (swap c d) (image (swap a b) x)) at run
  rw [turn,turn'] at run
  have := first.shorter
  have := last.shorter
  exact ⟨y,r,j,last.filled,last.stay.trans first.stay,Nat.le_trans last.gain first.gain,
    last.small,by omega,bound,run⟩

#print axioms improve_pair
end Geo.Basin
