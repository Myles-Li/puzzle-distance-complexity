-- SPDX-License-Identifier: MIT
-- 两段只动新牌的路径各占 t 步。截下中段时保留所有真实转移和付费旧牌。
import PadMiddlePeak
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1400000
variable {n t k j s u : Nat} {X : Normal n} {l L : List (Number n)}
  {U V A B : Normal (n+t)} {i d : Number n}

theorem Invoice.safe (first : Rooted X t U) (p : Invoice U s V l u)
    (cut : ∀ i, i∉L → i∉l) (cost : l.length≤k) (out : u≤2*k) :
    Walk (Safe X t k L) U s V := by
  induction p with
  | root => exact .root
  | @good s A B l u j p e h d ih =>
    refine .snoc (ih cut cost out) ⟨e,p.here first cut cost out,
      (p.good e h d).here first cut cost out,?_⟩
    intro i q _
    have eq : i=j := lift_inj _ _ (e.1.unique _ _ (q.trans h.symm))
    subst i
    exact d
  | @bad s A B l u j p e h d ih =>
    have sub : ∀ i, i∉L → i∉l := fun i ne m => cut i ne (List.mem_cons_of_mem _ m)
    have c : l.length≤k := by rw [List.length_cons] at cost; omega
    refine .snoc (ih sub c out) ⟨e,p.here first sub c out,
      (p.bad e h d).here first cut cost out,?_⟩
    intro i q ne
    have eq : i=j := lift_inj _ _ (e.1.unique _ _ (q.trans h.symm))
    exact (cut i ne (List.mem_cons.mpr (.inl eq))).elim
  | @other s A B l u j p e h o ih =>
    have small : u≤2*k := by omega
    refine .snoc (ih cut cost small) ⟨e,p.here first cut cost small,
      (p.other e h o).here first cut cost out,?_⟩
    intro i q _
    exact (alone o i (e.1.unique _ _ (q.trans h.symm))).elim

theorem middle (t : Nat) (ok : Filled n X) (blank : X.2=corner n)
    (short : ∀ i, Geo.weight (rowGoal n) X i≤2) (hj : j≤k)
    (w : Walk (RealEdge (n+t)) (pad t X) (Geo.score n X+2*t+2*j) (rowGoal (n+t))) :
    ∃ U V l, Middle X t k U V l ∧ l.length≤j := by
  let m := Geo.score n X+2*j
  obtain ⟨U,a,p⟩ := split (a:=t) (b:=m+t) w (by dsimp [m]; omega)
  obtain ⟨V,b,c⟩ := split (a:=m) (b:=t) p rfl
  have h := (before ok blank a (Nat.le_refl _)).2
  have f : Filled (n+t) U := by
    have end_full {e : Nat} {A B : Normal (n+t)} (w : Walk (RealEdge (n+t)) A e B)
        (z : Filled (n+t) A) : Filled (n+t) B := by
      induction w with
      | root => exact z
      | snoc _ e ih => exact advance ih e
    exact end_full a (pad_full t ok blank)
  have hn : 0<n := by have := ok.1.blank; unfold InBoard at this; omega
  have back : Walk (RealEdge (n+t)) (pad t (rowGoal n)) t V := by
    rw [pad_goal]; exact reverse_path c
  have v := (before (goal_full hn) rfl back (Nat.le_refl _)).2
  obtain ⟨l,u,r⟩ := issue n t b
  have price := r.tally
  rw [copy_debt h,copy_debt v,Geo.zero_score] at price
  dsimp [m] at price
  have init : Rooted X t U := ⟨ok,blank,h,f,short⟩
  have bound : l.length≤k := by omega
  exact ⟨U,V,l,⟨h,v,bound,⟨_,r.safe init (fun _ q => q) bound (by omega)⟩⟩,by omega⟩

#print axioms middle
end MDPad

