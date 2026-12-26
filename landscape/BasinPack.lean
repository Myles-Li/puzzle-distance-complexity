/-
SPDX-License-Identifier: MIT
给出覆盖全部错位标签的解码轨迹。开链按两空格距离收费，每闭环至少另花两个单位。
-/
import BasinTrace
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Ink
set_option maxHeartbeats 1100000
variable {n : Nat} {x y : Normal n} {z b : XY} {l : List (Number n)}
  {i : Number n}

structure Track (x y : Normal n) (z b : XY) (l : List (Number n))
    (rs : List XY) (w : List Pulse) : Prop where
  trace : Trace x y l z rs w
  order : Sorted n rs
  comes : ∀ v, v∈rs → ∃ i, i∈l ∧ y.1 i=v
  cost : w.length=total (l.map (weight x y))
  pay : md z b+2*rs.length≤w.length

theorem make_track (ox : Filled n x) (oy : Filled n y) (tip : Tip x y z b l)
    (ok : Distinct l) (different : ∀ i, i∈l → x.1 i≠y.1 i) :
    ∃ rs w, Track x y z b l rs w := by
  generalize size : l.length=k
  induction k using Nat.strongInductionOn generalizing z b l with
  | ind k ih =>
    by_cases empty : l=[]
    · subst l
      have together := (tip.next z (.inl rfl)).resolve_right (by simp)
      exact ⟨[],[],.stop z,trivial,by simp,rfl,by simp [md,together]⟩
    have pick : ∃ i, i∈l ∧ (z=b → ∀ j, j∈l → idx n (y.1 j)≤idx n (y.1 i)) ∧
        (z≠b → y.1 i=z) := by
      by_cases same : z=b
      · obtain ⟨i,m,highest⟩ := choose_top (fun j => idx n (y.1 j)) empty
        exact ⟨i,m,fun _ => highest,fun ne => False.elim (ne same)⟩
      obtain ⟨i,m,atZ⟩ := (tip.next z (.inl rfl)).resolve_left same
      exact ⟨i,m,fun e => False.elim (same e),fun _ => atZ⟩
    obtain ⟨i,mi,highest,atZ⟩ := pick
    have step := tip.peel ox mi (Classical.or_iff_not_imp_left.mpr atZ)
    have less : (remove i l).length<k := by
      rw [←size]
      exact (remove_bound i l).2 mi
    obtain ⟨rs,tail,t⟩ := ih _ less step (fresh_filter _ ok)
      (fun j m => different j (List.mem_filter.mp m).1) rfl
    obtain ⟨walk,wlen,wpos⟩ := route (y.1 i) (x.1 i)
    have positive : 0<walk.length := by
      by_cases h : 0<walk.length
      · exact h
      exact False.elim (different i mi (by unfold md at wlen; exact Prod.ext (by omega) (by omega)))
    have payment := t.pay
    have origins (v : XY) (mv : v∈rs) : ∃ j, j∈l ∧ y.1 j=v := by
      obtain ⟨j,mj,eq⟩ := t.comes v mv
      exact ⟨j,(List.mem_filter.mp mj).1,eq⟩
    have length (a : Bool) :
        (tag a walk++tail).length=total (l.map (weight x y)) := by
      rw [List.length_append,tag_len,wlen,t.cost,peel_mass _ ok mi]
      unfold weight md
      omega


    by_cases e : z=b
    · rw [if_pos e] at payment
      refine ⟨y.1 i::rs,tag true walk++tail,
        Trace.next (some (y.1 i)) walk mi positive rfl wpos.symm t.trace,
        ⟨oy.1.labeled i,?_,t.order⟩,?_,length true,?_⟩
      · intro v mem
        obtain ⟨j,mj,rfl⟩ := t.comes v mem
        have le := highest e j (List.mem_filter.mp mj).1
        have ne : idx n (y.1 j)≠idx n (y.1 i) := by
          intro same
          have id := oy.1.unique j i (idx_inj (oy.1.labeled j) (oy.1.labeled i) same)
          exact (of_decide_eq_true (List.mem_filter.mp mj).2) id
        omega
      · intro v mv
        rcases List.mem_cons.mp mv with eq|m
        · exact ⟨i,mi,eq.symm⟩
        exact origins _ m
      rw [List.length_cons,List.length_append,tag_len,e]
      simp only [md] at payment wlen ⊢
      omega
    rw [if_neg e] at payment
    have start := atZ e
    rw [start] at wpos wlen
    refine ⟨rs,tag false walk++tail,
      Trace.next none walk mi positive start wpos.symm t.trace,
      t.order,origins,length false,?_⟩
    rw [List.length_append,tag_len]
    simp only [md] at payment wlen ⊢
    omega

end Geo.Basin.Ink
