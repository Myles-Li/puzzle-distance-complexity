-- SPDX-License-Identifier: MIT
-- 外部空格道路。每带进出用相邻的两行，右端连到上一带。编号仍按数字去向，和空格相反。
import PayerField
open ClearRows
namespace Geo.Comb
variable {n k h j i : Nat} {e : Int} {v : XY}

def streets (n h : Nat) (v : XY) :=
  6≤v.1 ∧ v.1≤(n:Int)-1 ∧ 0≤v.2 ∧ v.2≤8*(h:Int)+1 ∧
    (v.1=(n:Int)-1 ∨ v.2%8≤1)

theorem street (size : 7≤n) (j : Nat) :
    ∃ a : Arc ((n:Int)-1,8*(j:Int)+1) ((n:Int)-1,8*(j:Int)),
      (∀ v, a.Has v → streets n j v ∧ 8*(j:Int)≤v.2) ∧
      ∀ i : Nat, 4*(i:Int)+9<n → a.Has (floor j i) := by
  let a := Arc.horiz ((n:Int)-1) 6 (8*(j:Int)+1)
  let b := Arc.horiz 6 ((n:Int)-1) (8*(j:Int))
  have off : a.Apart b := by
    intro v ha hb
    simp only [a,b,Arc.has_h] at ha hb
    omega
  refine ⟨a.cat b (by simp [Adj]) off,?_,?_⟩
  · intro v hv
    simp only [Arc.has_cat,a,b,Arc.has_h,Arc.between] at hv
    unfold streets
    omega
  intro i hi
  apply Arc.has_cat.mpr
  left
  simp only [a,Arc.has_h,floor,Arc.between,and_true]
  omega

theorem route_body (size : 7≤n) (h : Nat) :
    ∃ a : Arc ((n:Int)-1,8*(h:Int)+1) ((n:Int)-1,0),
      (∀ v, a.Has v → streets n h v) ∧
      ∀ j, j≤h → ∀ i : Nat, 4*(i:Int)+9<n → a.Has (floor j i) := by
  induction h with
  | zero =>
    obtain ⟨a,inside,access⟩ := street size 0
    refine ⟨a,fun v hv => (inside _ hv).1,?_⟩
    intro j hj i hi
    rw [show j=0 by omega]
    exact access _ hi
  | succ h ih =>
    obtain ⟨old,inside,access⟩ := ih
    obtain ⟨band,shape,touch⟩ := street size (h+1)
    let bridge := Arc.vert (8*(h:Int)+7) (8*(h:Int)+2) ((n:Int)-1)
    have away : band.Apart bridge := by
      intro v hv mem
      have upper := (shape _ hv).2
      simp only [bridge,Arc.has_v,Arc.between] at mem
      omega
    let head := band.cat bridge (by simp [Adj];omega) away
    have disjoint : head.Apart old := by
      intro v hv lower
      have low := inside _ lower
      unfold streets at low
      rcases Arc.has_cat.mp hv with upper|joint
      · have := (shape _ upper).2
        omega
      simp only [bridge,Arc.has_v,Arc.between] at joint
      omega
    refine ⟨head.cat old (by simp [Adj];omega) disjoint,?_,?_⟩
    · intro v hv
      rcases Arc.has_cat.mp hv with up|down
      · rcases Arc.has_cat.mp up with main|joint
        · exact (shape _ main).1
        simp only [bridge,Arc.has_v,Arc.between] at joint
        unfold streets
        omega
      have s := inside _ down
      unfold streets at s ⊢
      omega
    intro j hj i hi
    by_cases eq : j=h+1
    · subst j
      exact Arc.has_cat.mpr (.inl (Arc.has_cat.mpr (.inl (touch i hi))))
    exact Arc.has_cat.mpr (.inr (access j (by omega) i hi))

theorem cap (room : Room n k h e) :
    ∃ a : Arc (0,(n:Int)-e) ((n:Int)-1,8*(h:Int)+2),
      ∀ v, a.Has v → 0≤v.1 ∧ v.1<n ∧ 8*(h:Int)+2≤v.2 ∧ v.2≤(n:Int)-e ∧
        (v.2=(n:Int)-e → v.1=0) ∧ (v.2=8*(h:Int)+7 ∨ v.1=(n:Int)-1 ∨ v.1=0) := by
  obtain ⟨_,left,_,high⟩ := room
  let a := Arc.vert ((n:Int)-e) (8*(h:Int)+7) 0
  let b := Arc.horiz 1 ((n:Int)-2) (8*(h:Int)+7)
  let c := Arc.vert (8*(h:Int)+7) (8*(h:Int)+2) ((n:Int)-1)
  have ab : a.Apart b := by
    intro v ha hb
    simp only [a,b,Arc.has_v,Arc.has_h,Arc.between] at ha hb
    omega
  let u := a.cat b (by simp [Adj]) ab
  have off : u.Apart c := by
    intro v hv hc
    simp only [u,a,b,c,Arc.has_cat,Arc.has_v,Arc.has_h,Arc.between] at hv hc
    omega
  refine ⟨u.cat c (by simp [Adj];omega) off,?_⟩
  intro v hv
  simp only [u,a,b,c,Arc.has_cat,Arc.has_v,Arc.has_h,Arc.between] at hv
  omega

structure Road (n k h : Nat) (e : Int) where
  path : Arc (0,(n:Int)-e) ((n:Int)-1,0)
  fits : path.Fits n
  off : ∀ v, path.Has v → ¬zone k h v
  low : ∀ v, path.Has v → e≤(actual n v).1
  unique : ∀ v, path.Has v → e=(actual n v).1 → v=(0,(n:Int)-e)
  reaches : ∀ j, j≤h → ∀ i, i<k → path.Has (floor j i)

theorem road_available (room : Room n k h e) : Nonempty (Road n k h e) := by
  obtain ⟨top,shape⟩ := cap room
  obtain ⟨_,left,low,high⟩ := room
  obtain ⟨a,body,reach⟩ := route_body (n:=n) (by omega) h
  have off : top.Apart a := by
    intro v hv mem
    have x := shape v hv
    have y := body v mem
    unfold streets at y
    omega
  let r := top.cat a (by simp [Adj];omega) off
  have bounds (v) (hv : r.Has v) :
      0≤v.1 ∧ v.1<n ∧ 0≤v.2 ∧ v.2≤(n:Int)-e ∧
      (v.2=(n:Int)-e → v.1=0) ∧ ¬zone k h v := by
    unfold zone
    rcases Arc.has_cat.mp hv with u|d
    · have s := shape v u
      omega
    have s := body v d
    unfold streets at s
    omega
  refine ⟨⟨r,?_,fun v hv => (bounds v hv).2.2.2.2.2,?_,?_,?_⟩⟩
  · intro v hv
    have := bounds v hv
    simp only [InBoard,actual]
    omega
  · intro v hv
    have := bounds v hv
    simp only [actual]
    omega
  · intro v hv row
    have := bounds v hv
    simp only [actual] at row
    apply Prod.ext <;> simp only <;> omega
  intro j hj i hi
  exact Arc.has_cat.mpr (.inr (reach j hj i (by omega)))

#print axioms street
#print axioms route_body
#print axioms cap
#print axioms road_available

end Geo.Comb
