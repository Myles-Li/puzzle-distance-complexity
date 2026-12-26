-- 同一小段内的所有单箱到达上界自动由票号不重复推出。
import sparse.TicketPlan
namespace Ticket
open SlideCore SharedGrid Freight MultiMatch Rated RatedLine
open SharedLine (total total_change total_mono finite_inj)
variable {k W G i j t x y r l M h K b s R N J P n : Nat}

theorem one_stub {p q : Stub} (time : p.burst=q.burst) (role : p.owner=q.owner)
    (num : p.serial=q.serial) (site : p.cell=q.cell) : p=q := by
  cases p;cases q
  simp only [Stub.mk.injEq]
  exact ⟨time,role,num,site⟩

theorem range_of {D i : Nat} (h : i<D) (j : Nat) : (j*D+i)/D=j := bdiv h j

theorem stamp_equal {D a i j : Nat} (h : i<D) (g : j<D) :
    (a*D+i)/D=(a*D+j)/D := (range_of h _).trans (range_of g _).symm

theorem burst_cap (g : Full k W G) (len : N=live k W G) (space : N≤M)
    (z : Perm M) (place : ∀ i, i<N → z i<N)
    (times : ∀ i, i<N → (decode k W (z i)).burst=i/(batch k W))
    (E : Nat → Leg) (r t y : Nat) (site : Cell) (xG : x<G)
    (matchEnd : ∀ i, i<N → 0<ending E r t y i →
      (decode k W (z i)).owner=t ∧ (decode k W (z i)).cell=site) :
    span (x*batch k W) (batch k W) (ending E r t y) ≤ W := by
  let pos := fun i => x*batch k W+i
  have ok (i) (hi : i<batch k W) : pos i<N :=
    Nat.lt_of_lt_of_eq (bgrow xG hi) len.symm
  apply finite_inj _ _ _ (fun j => (decode k W (z (pos j))).serial)
  · intro i _;unfold ending;split <;>omega
  · intro i hi _
    have p := place _ (ok _ hi)
    exact (g.stub (Nat.lt_of_lt_of_eq p len)).2.2.1
  intro i j hi hj u v eq
  have a := matchEnd _ (ok _ hi) u
  have b := matchEnd _ (ok _ hj) v
  have time := (times _ (ok _ hi)).trans ((stamp_equal hi hj).trans (times _ (ok _ hj)).symm)
  have e := one_stub time (a.1.trans b.1.symm) eq (a.2.trans b.2.symm)
  have p := z.sep _ _ (Nat.lt_of_lt_of_le (ok _ hi) space)
    (Nat.lt_of_lt_of_le (ok _ hj) space) (stub_unique e)
  dsimp only [pos] at p;omega

namespace View
variable (v : View k W G N M) (seq : Nat → Season R)

def oneWay (J i : Nat) := (v.arc i).row (seq (clock k W J i))
def otherWay (J i : Nat) := (v.arc i).col (seq (clock k W J i))

theorem h_cap (xG : x<G) (r t y J : Nat) :
    span (x*batch k W) (batch k W) (ending (v.oneWay seq J) r t y) ≤ W := by
  apply burst_cap v.data v.size v.space v.left v.inLeft v.times _ _ _ _ (r,y) xG
  intro i _ u
  unfold ending at u
  split at u
  · rename_i h
    exact ⟨h.2.1,Prod.ext h.1 h.2.2⟩
  omega

theorem v_cap (xG : x<G) (r t y J : Nat) :
    span (x*batch k W) (batch k W) (ending (v.otherWay seq J) r t y) ≤ W := by
  apply burst_cap v.data v.size v.space v.right v.inRight v.final _ _ t _ (y,r) xG
  intro i hi u
  unfold ending at u
  split at u
  · rename_i h
    exact ⟨(v.same i hi).symm.trans h.2.1,Prod.ext h.2.2 h.1⟩
  omega

end View
#print axioms View.h_cap
#print axioms View.v_cap
end Ticket
