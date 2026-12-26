-- 只按实际货物的起止大箱、角色计数。无需指定每个格的通过时间。
import sparse.MeshStops
namespace Rated
open SlideCore SharedGrid RatedLine TimedDrain
variable {k b R s d i j t r x y l a c n N P Q J h H sup cap w : Nat}
    {e : Leg} {g : Pattern R} {E : Nat → Leg}

def loading (E : Nat → Leg) (r t i j x : Nat) :=
  if (E x).index=r ∧ (E x).role=t ∧ (E x).first=i ∧ (E x).last=j then 1 else 0
def ending (E : Nat → Leg) (r t j x : Nat) :=
  if (E x).index=r ∧ (E x).role=t ∧ (E x).last=j then 1 else 0
def depart (E : Nat → Leg) (k d s i : Nat) := (E i).start k d s
def arriveAt (E : Nat → Leg) (k d s i : Nat) := (E i).stop k d s

structure Loads (E : Nat → Leg) (k a J w c cap : Nat) : Prop where
  enough : ∀ z, z<J → ∀ r t i j, r<k → t<2 → i<k → j<k → i≠j →
    c≤span (a+z*w) w (loading E r t i j)
  limit : ∀ z, z<J → ∀ r t j, r<k → t<2 → j<k →
    span (a+z*w) w (ending E r t j)≤cap

theorem on_board (u : FitsWidth k d R s) (db : d≤b) (o : (E x).on k R)
    (p : g.fits (E x)) (lk : l<4*k) (ij : i<j) (jk : j<k) :
    loading E (l/4) (sign l) (oriented k l i) (oriented k l j) x ≤
      flight (strip u db g lk) (plain (depart E k d s)) (arriveAt E k d s) i j x := by
  unfold loading
  split
  · rename_i h
    have z := strict_lane u o ij jk h.1 h.2.1 h.2.2.1 h.2.2.2
    unfold flight
    rw [if_pos]
    · omega
    have a := beacon_ok (u.place (g.inc (sign l))) k l i
    have f := beacon_ok (u.place (g.out (sign l))) k l j
    dsimp only [strip,plain,depart,arriveAt]
    rw [Pattern.start u o p,Pattern.stop u o p,z,h.2.2.1,h.2.2.2,
      SharedGrid.reflect l (Nat.lt_trans ij jk),SharedGrid.reflect l jk]
    exact ⟨a.1,a.2,f.1,f.2,fun eq => by rw [eq];rfl⟩
  exact Nat.zero_le _

theorem at_end (u : FitsWidth k d R s) (db : d≤b) (o : (E x).on k R)
    (p : g.fits (E x)) (lk : l<4*k) (jk : j<k) :
    arrive (arriveAt E k d s) ((strip u db g lk).dest j) x ≤
      ending E (l/4) (sign l) (oriented k l j) x := by
  unfold arrive
  split
  · rename_i eq
    rw [ending,if_pos (Pattern.stop_data u o p jk eq)]
    omega
  exact Nat.zero_le _

theorem load_grid (u : FitsWidth k d R s) (db : d≤b)
    (o : ∀ j, j<N → (E j).on k R)
    (bound : a+J*w≤N) (p : ∀ j, a≤j → j<a+J*w → g.fits (E j))
    (v : Loads E k a J w c cap) :
    SupplyGrid (g.grid u db) (plain (depart E k d s)) (arriveAt E k d s) N a J w c cap := by
  have clock (t) (ht : t<J) : a+t*w+w≤a+J*w := by
    have := Nat.mul_le_mul_right w ht
    rw [Nat.succ_mul] at this
    omega
  refine ⟨?_,?_⟩
  · intro l lk
    rw [Pattern.line _ _ _ lk]
    have low : l/4<k := by omega
    have role : sign l<2 := by unfold sign;omega
    refine ⟨(leg_fleets u o).barrier l,?_,?_,?_⟩
    · exact fun j lo hi le => Pattern.head u (o _ (by omega)) (p _ lo hi) le
    · intro t ht i j ij jk
      have a1 := orient_bound l (Nat.lt_trans ij jk)
      have a2 := orient_bound l jk
      have diff : oriented k l i≠oriented k l j := by
        intro e
        have eq := congrArg (oriented k l) e
        rw [SharedGrid.reflect l (Nat.lt_trans ij jk),SharedGrid.reflect l jk] at eq
        omega
      refine Nat.le_trans (v.enough t ht _ _ _ _ low role a1 a2 diff) (span_le ?_)
      intro x lo hi
      have endT := clock t ht
      have := Nat.zero_le (t*w)
      exact on_board u db (o _ (by omega)) (p _ (by omega) (by omega)) lk ij jk
    intro j jk t ht
    refine Nat.le_trans (span_le ?_) (v.limit t ht _ _ _ low role (orient_bound l jk))
    intro x lo hi
    have endT := clock t ht
    have := Nat.zero_le (t*w)
    exact at_end u db (o _ (by omega)) (p _ (by omega) (by omega)) lk jk
  intro x lo hi
  have ok := o x (by omega)
  have lk := (Leg.data u ok).1
  refine ⟨_,_,lk,orient_bound ((E x).number d s) ok.2.2.2.2.1,?_⟩
  rw [Pattern.line _ _ _ lk]
  exact Pattern.stop u ok (p x lo hi)

#print axioms load_grid
end Rated
