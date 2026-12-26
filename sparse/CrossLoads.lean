-- 每个小段可以包含不同数量的事件。控制每个端点大箱的到货数和严格跨箱的两点供给。
import sparse.CrossStops
namespace Rated.Mixed
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap w : Nat}
    {e : Leg} {g : Pattern R} {E : Nat → Leg} {f : Arc} {tick : Dest}


structure Loads (E : Nat → Leg) (k a w c cap : Nat) : Prop where
  enough : ∀ r t i j, r<k → t<2 → i<k → j<k → i≠j → c≤span a w (loading E r t i j)
  limit : ∀ r t j, r<k → t<2 → j<k → span a w (ending E r t j)≤cap

theorem strict_hit (u : FitsWidth k d R s) (db : d≤b) (o : (E x).on k R)
    (p : Level k (E x)) (lk : l<4*k) (ij : i<j) (jk : j<k) :
    loading E (l/4) (sign l) (oriented k l i) (oriented k l j) x ≤
      flight (strip u db (flat u.2.1) lk) (plain (depart E k d s)) (arriveAt E k d s) i j x := by
  unfold loading
  split
  · rename_i h
    have z := strict_lane u o ij jk h.1 h.2.1 h.2.2.1 h.2.2.2
    unfold flight
    rw [if_pos]
    · omega
    have a := beacon_ok (u.place o.2.2.2.2.2.1) k l i
    have f := beacon_ok (u.place o.2.2.2.2.2.2) k l j
    dsimp only [strip,plain,depart,arriveAt]
    rw [Leg.start,Leg.inlet,beacon_code o.2.2.2.1 (u.place o.2.2.2.2.2.1),
      Leg.stop,Leg.endpt,beacon_code o.2.2.2.2.1 (u.place o.2.2.2.2.2.2),z,h.2.2.1,h.2.2.2,
      SharedGrid.reflect l (Nat.lt_trans ij jk),SharedGrid.reflect l jk]
    refine ⟨a.1,a.2,f.1,f.2,?_⟩
    intro eq
    have rim := orient_edge (Nat.lt_trans ij jk) l (show rim k i from Or.inl eq)
    rw [←h.2.2.1] at rim
    rw [eq,p.1 rim];rfl
  exact Nat.zero_le _

theorem end_hit (u : FitsWidth k d R s) (db : d≤b) (o : (E x).on k R)
    (lk : l<4*k) (jk : j<k) :
    Cross.targets (strip u db (flat u.2.1) lk) (arriveAt E k d s) j x ≤
      ending E (l/4) (sign l) (oriented k l j) x := by
  unfold Cross.targets
  split
  · rename_i reg
    obtain ⟨eq,id⟩ := target_pos u db o lk ⟨jk,reg⟩
    have h := (E x).ident o.2.1 d s
    rw [eq] at h
    rw [ending,if_pos ⟨h.1.symm,h.2.1.symm,by rw [←id,SharedGrid.reflect _ o.2.2.2.2.1]⟩]
    omega
  exact Nat.zero_le _

theorem load_grid (u : FitsWidth k d R s) (db : d≤b)
    (o : ∀ j, j<N → (E j).on k R) (lev : ∀ j, j<N → Level k (E j))
    (asc : Cross.Asc tick) (last : tick (P*J)=N)
    (v : ∀ t, t<P*J → Loads E k (tick t) (tick (t+1)-tick t) c cap) :
    Cross.Grid ((flat u.2.1).grid u db) (depart E k d s) (arriveAt E k d s) tick N J P c cap := by
  have clock (t) (ht : t<P*J) : tick t+(tick (t+1)-tick t)≤N := by
    rw [Nat.add_sub_of_le (asc _ _ (Nat.le_succ t))]
    exact Nat.le_trans (asc _ _ ht) (Nat.le_of_eq last)
  refine ⟨?_,?_⟩
  · intro l lk
    rw [Pattern.line _ _ _ lk]
    have low : l/4<k := by omega
    have role : sign l<2 := by unfold sign;omega
    refine ⟨(leg_fleets u o).barrier l,?_,?_,?_,?_,?_⟩
    · intro j hj
      change beacon k d l (0*s) 0≤_ → beacon k d l (0*s) 0≤_
      rw [Nat.zero_mul]
      exact aligned_start u (o j hj) (lev j hj)
    · intro j hj reg
      change _ = beacon k d l (0*s) 0
      rw [Nat.zero_mul]
      exact aligned_end u db (o j hj) (lev j hj) lk reg (Or.inl rfl)
    · intro j hj reg
      change _ = beacon k d l (0*s) (k-1)
      rw [Nat.zero_mul]
      exact aligned_end u db (o j hj) (lev j hj) lk reg (Or.inr (by have := u.1;omega))
    · intro t ht i j ij jk
      have a1 := orient_bound l (Nat.lt_trans ij jk)
      have a2 := orient_bound l jk
      have diff : oriented k l i≠oriented k l j := by
        intro e
        have eq := congrArg (oriented k l) e
        rw [SharedGrid.reflect l (Nat.lt_trans ij jk),SharedGrid.reflect l jk] at eq
        omega
      refine Nat.le_trans ((v t ht).enough _ _ _ _ low role a1 a2 diff) (span_le ?_)
      intro x _ hi
      have xn := Nat.lt_of_lt_of_le hi (clock t ht)
      exact strict_hit u db (o _ xn) (lev _ xn) lk ij jk
    intro j jk t ht
    refine Nat.le_trans (span_le ?_) ((v t ht).limit _ _ _ low role (orient_bound l jk))
    intro x _ hi
    exact end_hit u db (o _ (Nat.lt_of_lt_of_le hi (clock t ht))) lk jk
  intro x hx
  have p := identify u db (o _ hx)
  exact ⟨_,p.1,_,p.2⟩

#print axioms load_grid
end Rated.Mixed

