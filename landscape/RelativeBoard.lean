/-
SPDX-License-Identifier: MIT
标准行序盘与左上空格坐标模型的双向图同构。
旋转只作用于位置函数和标签，保持空格交换、最短长度与日志的不同状态计数。
-/
import RelativeRank
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt.Reversed
set_option maxHeartbeats 1100000
variable {T U : Type} {n k : Nat} {x y : Box T} {a b : Puzzle n} {u v : Normal n}
attribute [local instance] Belt.eqPuzzle

def transform (n : Nat) (f : U → T) (x : Box T) : Box U :=
  (fun i => mirror n (x.1 (f i)), mirror n x.2)

theorem transform_edge (f : U → T) (inj : ∀ i j, f i=f j → i=j) (onto : ∀ j, ∃ i, f i=j)
    (e : RealEdge n x y) : RealEdge n (transform n f x) (transform n f y) := by
  obtain ⟨ok,inside,step,move,t,hit⟩ := e
  obtain ⟨i,rfl⟩ := onto t
  refine ⟨⟨mirror_box ok.blank,fun i => mirror_box (ok.labeled (f i)),
      fun i eq => ok.apart (f i) (mirror_inj n eq),
      fun i j eq => inj i j (ok.unique _ _ (mirror_inj n eq))⟩,
    mirror_box inside,mirror_step n step,?_,i,congrArg (mirror n) hit⟩
  funext j
  simp only [transform,move,scatter]
  by_cases eq : x.1 (f j)=y.2
  · simp [eq]
  · simp [eq,show mirror n (x.1 (f j))≠mirror n y.2 from mt (mirror_inj n) eq]

theorem transform_walk (f : U → T) (inj : ∀ i j, f i=f j → i=j) (onto : ∀ j, ∃ i, f i=j)
    (w : Walk (RealEdge n) x k y) :
    Walk (RealEdge n) (transform n f x) k (transform n f y) := by
  induction w with
  | root => exact .root
  | snoc _ e ih => exact .snoc ih (transform_edge f inj onto e)

def rotate (n : Nat) (a : Puzzle n) : Normal n := transform n (original n) a
def restore (n : Nat) (v : Normal n) : Puzzle n := transform n (number n) v

theorem restore_rotate (n : Nat) (a : Puzzle n) : restore n (rotate n a)=a := by
  refine Prod.ext ?_ (twice n a.2)
  funext i
  simp only [restore,rotate,transform,orig_number,twice]

theorem rotate_restore (n : Nat) (v : Normal n) : rotate n (restore n v)=v := by
  refine Prod.ext ?_ (twice n v.2)
  funext i
  simp only [restore,rotate,transform,number_orig,twice]

theorem rotate_inj (n : Nat) (a b : Puzzle n) (eq : rotate n a=rotate n b) : a=b := by
  have e := congrArg (restore n) eq
  rwa [restore_rotate,restore_rotate] at e

theorem restore_inj (n : Nat) (u v : Normal n) (eq : restore n u=restore n v) : u=v := by
  have e := congrArg (rotate n) eq
  rwa [rotate_restore,rotate_restore] at e

theorem rotate_start (n : Nat) : rotate n (start n)=rowGoal n := by
  refine Prod.ext ?_ (origin_to_goal n)
  funext i
  exact twice n (cell n i)

theorem restore_goal (n : Nat) : restore n (rowGoal n)=start n := by
  rw [←rotate_start,restore_rotate]

theorem rotate_edge (e : RealEdge n a b) : RealEdge n (rotate n a) (rotate n b) :=
  transform_edge (original n) (original_inj n) (fun j => ⟨number n j,orig_number n j⟩) e

theorem restore_edge (e : RealEdge n u v) : RealEdge n (restore n u) (restore n v) :=
  transform_edge (number n) (number_inj n) (fun j => ⟨original n j,number_orig n j⟩) e

theorem rotate_walk (w : Walk (RealEdge n) a k b) :
    Walk (RealEdge n) (rotate n a) k (rotate n b) :=
  transform_walk (original n) (original_inj n) (fun j => ⟨number n j,orig_number n j⟩) w

theorem restore_walk (w : Walk (RealEdge n) u k v) :
    Walk (RealEdge n) (restore n u) k (restore n v) :=
  transform_walk (number n) (number_inj n) (fun j => ⟨original n j,number_orig n j⟩) w

theorem rotate_iff :
    Walk (RealEdge n) (rotate n a) k (rotate n b) ↔ Walk (RealEdge n) a k b := by
  refine ⟨fun w => ?_,rotate_walk⟩
  have h := restore_walk w
  rwa [restore_rotate,restore_rotate] at h

theorem transport :
    Walk (RealEdge n) (rotate n a) k (rowGoal n) ↔ Walk (RealEdge n) a k (start n) := by
  rw [←rotate_start]
  exact rotate_iff

theorem transport_exact :
    Exact (RealEdge n) (rotate n a) (rowGoal n) k ↔ Exact (RealEdge n) a (start n) k := by
  unfold Exact
  simp only [transport]

theorem transform_full (f : U → T) (inj : ∀ i j, f i=f j → i=j) (onto : ∀ j, ∃ i, f i=j)
    (full : Filled n x) : Filled n (transform n f x) := by
  obtain ⟨ok,all⟩ := full
  refine ⟨⟨mirror_box ok.blank,fun i => mirror_box (ok.labeled (f i)),
      fun i eq => ok.apart (f i) (mirror_inj n eq),
      fun i j eq => inj i j (ok.unique _ _ (mirror_inj n eq))⟩,?_⟩
  intro z bound ne
  have out : mirror n z≠x.2 := by
    intro eq
    have same := congrArg (mirror n) eq
    rw [twice] at same
    exact ne same
  obtain ⟨j,atZ⟩ := all _ (mirror_box bound) out
  obtain ⟨i,rfl⟩ := onto j
  exact ⟨i,(congrArg (mirror n) atZ).trans (twice n z)⟩

theorem rotate_full (full : Filled n a) : Filled n (rotate n a) :=
  transform_full (original n) (original_inj n) (fun j => ⟨number n j,orig_number n j⟩) full

theorem goal_full (pos : 0<n) : Filled n (rowGoal n) := by
  rw [←rotate_start]
  exact rotate_full (start_filled pos)

theorem cardinal_inj [DecidableEq T] [DecidableEq U] (f : T → U)
    (inj : ∀ i j, f i=f j → i=j) (l : List T) : cardinal (l.map f)=cardinal l := by
  have fresh := OptimalSearch.distinct_image inj (dedup_distinct l)
  have equal (y : U) : y ∈ (dedup l).map f ↔ y ∈ dedup (l.map f) := by
    simp only [List.mem_map,mem_dedup]
  have upper := length_le (dedup_distinct (l.map f)) (fun y => (equal y).mpr)
  have lower := length_le fresh (fun y => (equal y).mp)
  rw [List.length_map] at upper lower
  exact Nat.le_antisymm upper lower

theorem rotate_count (n : Nat) (l : List (Puzzle n)) :
    cardinal (l.map (rotate n))=cardinal l := cardinal_inj _ (rotate_inj n) l

#print axioms rotate_start
#print axioms rotate_iff
#print axioms transport_exact
#print axioms rotate_full
#print axioms rotate_count
end Belt.Reversed
