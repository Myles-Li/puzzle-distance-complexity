-- 判断样本中可解盘的占比，并证明在任意固定标签仍给定时，两类仍各占一半。
import sparse.BoardRoster
import sparse.ExactSort
import SlideLower
namespace SampleFlux
open Freight SharedLine SlideCore SlideCore.Finishing ExactShift Lane
variable {n M k : Nat} {A : Nat → Board} {B C : Board} {p q x y : Cell}

def wins (n : Nat) (B : Board) := ∃ p, Solvable n B p

noncomputable def accept (n : Nat) (B : Board) : Nat := by
  let _ := Classical.propDecidable (wins n B)
  exact if wins n B then 1 else 0

theorem at_goal (hn : 5≤n) : inside n (corner n) := by simp [inside,corner];omega

theorem moved (w : Run n B C p q k) (r : Regular n B) :
    Regular n C ∧ C q = B p := by
  induction w with
  | stop => exact ⟨r,rfl⟩
  | step hp hq _ _ ih =>
    obtain ⟨a,b⟩ := ih (r.sw hp hq)
    rw [sw_right] at b
    exact ⟨a,b⟩

theorem criterion (hn : 5≤n) (r : Regular n B) (p0 : inside n p) (bp : B p = corner n) :
    wins n B ↔ painted n B p = painted n id (corner n) := by
  constructor
  · rintro ⟨x,k,w⟩
    have eq := r.inj (bp.trans (reached w).2.2.symm)
    subst x
    exact painted_run w r.inj r.ok
  intro h
  obtain ⟨C,w⟩ := walk_to p0 (at_goal hn) (dist_cap p0 (at_goal hn)) B
  obtain ⟨per,c⟩ := moved w r
  have same := (painted_run w r.inj r.ok).symm.trans h
  have even : sign (area n n) C=sign (area n n) id := by
    unfold painted at same
    split at same
    · exact same
    have z := congrArg Bool.not same
    simpa using z
  exact ⟨p,_,w.trans (parity_solve hn per (at_goal hn) (c.trans bp) even)⟩

theorem regular_rename (r : Regular n B) (ix : inside n x) (iy : inside n y) :
    Regular n (rename x y B) := by
  obtain ⟨a,ia,eq⟩ := r.board.onto _ ix
  obtain ⟨b,ib,f⟩ := r.board.onto _ iy
  rw [←eq,←f,←at_input r.inj]
  exact r.sw ia ib

theorem flips (hn : 5≤n) (r : Regular n B) (ix : inside n x) (iy : inside n y)
    (ne : x≠y) (cx : corner n≠x) (cy : corner n≠y) :
    accept n B + accept n (rename x y B)=1 := by
  obtain ⟨p,hp,bp⟩ := r.board.onto _ (at_goal hn)
  have bp' : rename x y B p=corner n := by simp [rename,bp,exchange,cx,cy]
  have flip : painted n (rename x y B) p = !(painted n B p) := by
    have e := sign_flip r.inj (on_all r.ok) ((amem _ _ _).mpr ix) ((amem _ _ _).mpr iy) ne
    simp only [painted,e];split <;> simp
  have h := criterion hn r hp bp
  have v := criterion hn (regular_rename r ix iy) hp bp'
  rw [flip] at v
  unfold accept
  by_cases a : wins n B
  · have z : ¬wins n (rename x y B) := by
      rw [v,h.mp a];cases painted n id (corner n) <;> decide
    rw [if_pos a,if_neg z]
  have z : wins n (rename x y B) := by
    rw [h] at a
    rw [v]
    revert a
    cases painted n B p <;> cases painted n id (corner n) <;> decide
  rw [if_neg a,if_pos z]

theorem spare_pair (hn : 5≤n) (q : Cell) :
    ∃ x y, inside n x ∧ inside n y ∧ x≠y ∧ corner n≠x ∧ corner n≠y ∧ q≠x ∧ q≠y := by
  obtain ⟨a,b⟩ := q
  by_cases h : b≤1
  · exact ⟨(0,2),(0,3),by simp only [inside,corner,Ne,Prod.mk.injEq];omega⟩
  exact ⟨(0,0),(0,1),by simp [inside,corner];omega⟩

theorem half (hn : 5≤n) (r : Roster (Regular n) M A)
    (q : Cell) (g : Board → Nat)
    (keep : ∀ B x y, q≠x → q≠y → g (rename x y B)=g B) :
    2*total M (fun a => accept n (A a)*g (A a)) = total M (fun a => g (A a)) := by
  obtain ⟨x,y,ix,iy,ne,cx,cy,qx,qy⟩ := spare_pair hn q
  have e := r.closed (rename x y) (fun _ k => regular_rename k ix iy)
    (fun _ _ => rename_twice _ _ _) (fun B => accept n B * g B)
  rw [Nat.two_mul]
  refine Eq.trans (congrArg (fun m => total M (fun a => accept n (A a)*g (A a)) + m) e) ?_
  dsimp only
  rw [←total_add]
  apply total_change
  intro a ha
  rw [keep _ _ _ qx qy,←Nat.add_mul,flips hn (r.ok _ ha) ix iy ne cx cy,Nat.one_mul]

theorem half_all (hn : 5≤n) (r : Roster (Regular n) M A) :
    2*total M (fun a => accept n (A a))=M := by
  simpa only [Nat.mul_one,total_const] using half hn r (corner n) (fun _ => 1) (fun _ _ _ _ _ => rfl)

#print axioms criterion
#print axioms half_all
end SampleFlux
