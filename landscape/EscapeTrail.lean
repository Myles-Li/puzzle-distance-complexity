/-
SPDX-License-Identifier: MIT
把成对的等分换位压成同一直线上的路径和净置换。
短末段负责严格降分。构造路径时用整盘换位引理保持可解性，实际行走另作局部计费。
-/
import EscapePivot
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Exit
set_option maxHeartbeats 1350000
variable {n k l r : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}

variable {axis rev : Bool} {f : XY → XY}

inductive Trail (n : Nat) (axis : Bool) : XY → Nat → (XY → XY) → Prop where
  | nil (a : XY) : Trail n axis a 0 id
  | pair {a b c : XY} {k : Nat} {f : XY → XY}
      (ha : InBoard n a) (hb : InBoard n b) (hc : InBoard n c) (ab : a≠b) (bc : b≠c)
      (row : side axis a=side axis b) (row' : side axis b=side axis c)
      (tail : Trail n axis c k f) :
      Trail n axis a (md a b+md b c+k) (fun v => f (swap b c (swap a b v)))

theorem Trail.inject (p : Trail n axis a k f) : ∀ u v, f u=f v → u=v := by
  induction p with
  | nil => exact fun _ _ h => h
  | pair _ _ _ _ _ _ _ _ ih =>
    exact fun _ _ h => swap_inj.mp (swap_inj.mp (ih _ _ h))

theorem Trail.fixes (p : Trail n axis a k f) (away : side axis b≠side axis a) : f b=b := by
  induction p with
  | nil => rfl
  | @pair a v w _ f _ _ _ _ _ h q _ ih =>
    have ba : b≠a := fun e => away (congrArg (side axis) e)
    have bv : b≠v := fun e => away ((congrArg (side axis) e).trans h.symm)
    have diff : side axis b≠side axis w := fun e => away (e.trans (h.trans q).symm)
    have bw : b≠w := fun e => diff (congrArg (side axis) e)
    simp only [swap,if_neg ba,if_neg bv,if_neg bw]
    exact ih diff

theorem Pivot.off (p : Pivot axis rev i x y) : x.2≠y.1 i := by
  rw [←p.home]
  exact Ne.symm (p.good.1.apart i)

-- 首次就降分时，任取第二次不增分的修复换位，合并为合法滑步。
theorem Pivot.strict (p : Pivot axis rev i x y) (size : 5≤n)
    (ok : Solvable n x) (blank : x.2=(rowGoal n).2) (gain : score n y<score n x) :
    Drop n x (5632*n) := by
  have hx := ok.1.1.labeled i
  have hy := p.good.1.labeled i
  have more : y≠rowGoal n := by
    intro done
    obtain ⟨l,solve⟩ := ok.2
    exact single_impossible ok.1 (goal_full (by omega)) solve blank hx hy p.diff (p.form.trans done)
  have supportAll : support y (labels n) := fun v _ => complete_labels n v
  obtain ⟨z,_,last⟩ := improve (by omega) p.good (p.home.trans blank) supportAll more
  obtain ⟨c,d,hc,hd,sc,sd,cd,act⟩ := last.form
  rw [p.home] at sc sd
  obtain ⟨k,price,path⟩ := pair_bound size ok.1 hx hy hc hd
    (Ne.symm (ok.1.1.apart i)) p.off sc sd p.diff cd
  change Walk (RealEdge n) x k (image (swap c d) (image (swap (x.1 i) (y.1 i)) x)) at path
  rw [p.form,act] at path
  exact ⟨z,k,price,path,Nat.lt_of_le_of_lt last.gain gain⟩

theorem Pivot.paired (p : Pivot axis rev i x y) (q : Pivot axis rev i y z)
    (size : 5≤n) (ok : Filled n x) :
    ∃ k, k≤5632*n ∧ Walk (RealEdge n) x k z := by
  have hx := ok.1.labeled i
  have hy := p.good.1.labeled i
  have hz := q.good.1.labeled i
  have sz := q.off
  rw [p.home] at sz
  obtain ⟨k,price,path⟩ := pair_bound size ok hx hy hy hz
    (Ne.symm (ok.1.apart i)) p.off p.off sz p.diff q.diff
  change Walk (RealEdge n) x k (image (swap (y.1 i) (z.1 i))
    (image (swap (x.1 i) (y.1 i)) x)) at path
  rw [p.form,q.form] at path
  exact ⟨k,price,path⟩

def Plan (axis : Bool) (i : Number n) (x : Normal n) :=
  ∃ k f, Trail n axis (x.1 i) k f ∧ k+md (x.1 i) ((rowGoal n).1 i)≤2*n ∧
    f x.2=x.2 ∧ score n (image f x)=score n x ∧ Drop n (image f x) (5632*n)

theorem empty_plan (axis : Bool) (i : Number n) (size : 0<n) (ok : Filled n x)
    (gain : Drop n x (5632*n)) : Plan axis i x :=
  ⟨0,id,.nil _,by rw [Nat.zero_add];exact md_bound (ok.1.labeled _) ((goal_full size).1.labeled _),
    rfl,rfl,gain⟩


theorem make_plan (size : 5≤n) (ok : Solvable n x) (blank : x.2=(rowGoal n).2)
    (lead : Lead axis rev i x) : Plan axis i x := by
  generalize bound : 2*n-md (x.1 i) ((rowGoal n).1 i)=m
  induction m using Nat.strongInductionOn generalizing x with
  | ind m ih =>
    obtain ⟨y,p⟩ := pivot (by omega) ok.1 blank lead
    by_cases gain : score n y<score n x
    · exact empty_plan _ _ (by omega) ok.1 (p.strict size ok blank gain)
    have eq : score n y=score n x := Nat.le_antisymm p.gain (by omega)
    obtain ⟨first,next,d₁⟩ := p.flat eq
    obtain ⟨z,q⟩ := pivot (by omega) p.good (p.home.trans blank) next
    obtain ⟨steps,budget,path⟩ := p.paired q size ok.1
    by_cases gain' : score n z<score n x
    · exact empty_plan _ _ (by omega) ok.1 ⟨z,steps,budget,path,gain'⟩
    have eq' : score n z=score n y := Nat.le_antisymm q.gain (by omega)
    obtain ⟨second,last,d₂⟩ := q.flat eq'
    have new : Solvable n z := by
      obtain ⟨_,solve⟩ := ok.2
      exact ⟨q.good,_,(reverse_path path).join solve⟩
    have less : 2*n-md (z.1 i) ((rowGoal n).1 i)<m := by
      have big := md_bound (q.good.1.labeled i) ((goal_full (show 0<n by omega)).1.labeled i)
      have pos := md_pos p.diff
      omega
    obtain ⟨k,f,t,small,stay,same,stop⟩ :=
      ih _ less new (q.home.trans (p.home.trans blank)) last rfl
    have word := Trail.pair (ok.1.1.labeled i) (p.good.1.labeled i) (q.good.1.labeled i)
      p.diff q.diff first second t
    refine ⟨_,_,word,by omega,?_,?_,?_⟩
    · change (image f (image (swap (y.1 i) (z.1 i))
        (image (swap (x.1 i) (y.1 i)) x))).2=x.2
      rw [p.form,q.form]
      exact stay.trans (q.home.trans p.home)
    · change score n (image f (image (swap (y.1 i) (z.1 i))
        (image (swap (x.1 i) (y.1 i)) x)))=score n x
      rw [p.form,q.form,same,eq',eq]
    change Drop n (image f (image (swap (y.1 i) (z.1 i))
      (image (swap (x.1 i) (y.1 i)) x))) _
    rw [p.form,q.form]
    exact stop

#print axioms make_plan
end Geo.Basin.Exit
