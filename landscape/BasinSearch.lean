/-
SPDX-License-Identifier: MIT
两种起点的量词分开。直接从极小盘开始时，任意平局选择都先搜完严格阈值分量。
从共同起点开始时，可为任一标记极小盘预先选好一个下降前缀，其后平局任选。
-/
import BasinPrefix
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Front
set_option maxHeartbeats 1150000
variable {n k R b m : Nat} {s x y z : Normal n} {C D E : List (Normal n)}

theorem many (volume : VolumeAtLeast n R b x)
    (all : ∀ y, Inside n R x y → y∈D) : b≤D.length := by
  obtain ⟨Y,inside,inj⟩ := volume
  have loc (i) := List.get_of_mem (all (Y i) (inside i))
  let f := fun i => Classical.choose (loc i)
  have get (i) : D.get (f i)=Y i := Classical.choose_spec (loc i)
  apply Ink.distinct_bound (fun i => (f i).val) (fun i => (f i).isLt)
  intro i j e
  have id : f i=f j := Fin.ext e
  exact inj i j ((get i).symm.trans ((congrArg D.get id).trans (get j)))

theorem outside {d : Nat} (a : Trap n R d s x) : ¬Inside n R x (rowGoal n) := by
  rintro ⟨k,p⟩
  have h := a.isolation _ _ p (Ne.symm a.unsolved)
  rw [zero_score] at h
  omega

def EveryOrder (x : Normal n) (R count : Nat) :=
  (∃ D, Run x [] D ∧ Done x D) ∧
  ∀ D, Run x [] D → Done x D →
    ∃ E z, Run x [] E ∧ ¬Done x E ∧ MinKey x E z ∧ Run x (z::E) D ∧
      score n x+R≤score n z ∧ (∀ y, y∈E ↔ Inside n R x y) ∧
      count≤E.length ∧ E.length≤mass n R

theorem bare {d : Nat} (a : Trap n R d s x) (positive : 0<R)
    (lo : VolumeAtLeast n R b x) (hi : VolumeAtMost n R (mass n R) x) :
    EveryOrder x R b := by
  refine ⟨complete a.solvable Run.stay,?_⟩
  intro D p done
  have safe : AllLow x x R R [] := by
    intro y pending low
    have same := pending.2.resolve_right (by simp)
    subst y
    exact ⟨0,.start low⟩
  obtain ⟨E,z,early,more,pick,post,high,added,full⟩ :=
    crosses (.inl rfl) positive (Nat.le_refl _) safe (outside a) p done
  have contained (y) (m : y∈E) := (added y m (by simp)).2
  exact ⟨E,z,early,more,pick,post,high,fun y => ⟨contained y,full y⟩,many lo full,
    hi _ E.get (fun i => contained _ (List.get_mem E i.val i.isLt)) (get_unique early.clean.1)⟩

def SomePrefix (s x : Normal n) (R count : Nat) :=
  ∃ C, Direct s x C ∧ (∃ D, Run s C D ∧ Done s D) ∧
  ∀ D, Run s C D → Done s D →
    ∃ E z, Run s C E ∧ ¬Done s E ∧ MinKey s E z ∧ Run s (z::E) D ∧
      score n x+(R-1)≤score n z ∧
      (∀ y, Inside n (R-1) x y → y∈E) ∧ count≤E.length


theorem after {d : Nat} (origin : Solvable n s) (a : Trap n R d s x)
    (space : 2≤R) (pos : 0<d) (lo : VolumeAtLeast n (R-1) b x) :
    SomePrefix s x R b := by
  obtain ⟨k,_,fall,_⟩ := a.descent
  obtain ⟨C,prior,_⟩ := falling fall (Nat.lt_of_lt_of_le pos a.value)
  refine ⟨C,prior,complete origin prior.log,?_⟩
  intro D p done
  obtain ⟨E,z,early,more,pick,post,high,_,full⟩ :=
    crosses (.inr prior.last) (show 0<R-1 by omega) (by omega)
      (direct_low prior (by omega)) (outside a) p done
  exact ⟨E,z,early,more,pick,post,high,full,many lo full⟩

end Geo.Basin.Front

namespace Geo.Basin
open Geo.Nest
set_option maxHeartbeats 1300000

theorem disjoint {n R : Nat} {x y : Normal n} (sep : Separated n R x y) :
    ∀ z, Inside n R x z → ¬Inside n R y z := by
  rintro z ⟨u,p⟩ ⟨v,q⟩
  have left := p.weaken (Nat.add_le_add_right (Nat.le_max_left (score n x) (score n y)) R)
  have right := q.reverse.weaken (Nat.add_le_add_right (Nat.le_max_right (score n x) (score n y)) R)
  exact sep.1 (u+v) (left.join right)

def District (n R d N count : Nat) :=
  ∃ s : Normal n, Arrive n (rowGoal n) s ∧ Stuck n R s ∧
    ∃ Y : Fin N → Normal n, (∀ i j, Y i=Y j → i=j) ∧
    (∀ i, Trap n R d s (Y i) ∧ VolumeAtLeast n R count (Y i) ∧
      VolumeAtMost n R (mass n R) (Y i) ∧ Front.EveryOrder (Y i) R count ∧
      Front.SomePrefix s (Y i) R count) ∧
    ∀ i j, i≠j → Separated n R (Y i) (Y j) ∧
      ∀ z, Inside n R (Y i) z → ¬Inside n R (Y j) z


theorem districts {n : Nat} (big : 512≤n) :
    let q := n/256
    let p := n/16
    let R := barrier n
    let N := multiplicity q
    2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧ District n R (depth q) N (p^p) := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have room : edge (buffer n+n/256)<(n:Int) := by unfold edge buffer; omega
  have large : 15*n≤16*barrier n := by unfold barrier buffer; omega
  obtain ⟨s,start,blank,⟨t,safe,eq⟩,Y,inj,reach⟩ := protected_origin two fit room
  have lang := depth_long two
  have other : s.2≠(1,1) := by rw [blank]; simp
  have size : 8*buffer n<n := by unfold edge at room; omega
  have safe' : Protected ((↑(8*buffer n:Nat):Int)+1) t := by
    rw [show ((↑(8*buffer n:Nat):Int)+1)=edge (buffer n) by unfold edge; omega]
    exact safe
  obtain ⟨i,h⟩ := at_start (by omega) size safe' (edge (buffer n+n/256),3)
  rw [←eq] at h
  have origin : Solvable n s := by
    obtain ⟨ok,k,p⟩ := start
    exact ⟨ok,k,reverse_path p⟩
  refine ⟨bit_growth big,large,s,start,h.stuck (by unfold barrier at large; omega) size,Y,inj,?_,?_⟩
  · intro a
    obtain ⟨ok,clear,high,k,path⟩ := reach a
    have u : Trap n (barrier n) (depth (n/256)) s (Y a) :=
      trap (by unfold barrier at large; omega) start other ok clear (by omega) high path
    have lo := volume_lower (p:=n/16) (R:=barrier n) ok clear.1 (by omega) (by omega) (by omega)
    have lo' := volume_lower (p:=n/16) (R:=barrier n-1) ok clear.1 (by omega) (by omega) (by omega)
    have hi := volume_upper ok clear
    exact ⟨u,lo,hi,Front.bare u (by omega) lo hi,Front.after origin u (by omega) (by omega) lo'⟩
  intro a b ne
  have sep : Separated n (barrier n) (Y a) (Y b) :=
    separate (reach a).1 (reach b).1 (reach a).2.1 (reach b).2.1 (fun e => ne (inj a b e))
  exact ⟨sep,disjoint sep⟩

#print axioms districts
#print axioms Front.bare
#print axioms Front.after
end Geo.Basin
