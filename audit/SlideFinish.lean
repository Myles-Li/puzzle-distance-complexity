-- SPDX-License-Identifier: MIT
-- 对实际可达盘按未归位数线性收费。有 N 个互异已归位点即可使用。
import SlideParity
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace SlideCore
namespace Finishing
open Lane
variable {n k N : Nat} {B A : Board} {x y a b z : Cell} {L : List Cell}

theorem whole (h : 5≤n) : fits n (0,0) n n := by simp [fits,h]
theorem here (h : inside n x) : within (0,0) n n x := by
  simpa [inside,within] using h
def rate (n : Nat) := 2992*(n+n)

-- 交换 x 与 A x，后者归位，且不会引入之前未动过的位置。
theorem peel (i : Inj A) (c : On L A) (e : A x≠x) :
    On (dropCell (A x) L) (swap x (A x) A) ∧ (dropCell (A x) L).length < L.length := by
  refine ⟨?_,(drop_len _ _).2 (c _ (i.moved e))⟩
  intro z bad
  have d : z≠A x := by intro eq; subst z; simp at bad
  apply drop_mem.mpr
  by_cases f : z=x
  · subst z; exact ⟨c _ e,d⟩
  rw [sw_away _ f d] at bad
  exact ⟨c _ bad,d⟩

theorem moved_exists (e : A≠id) : ∃ x, A x≠x := by
  apply Classical.byContradiction; intro h
  exact e (funext (fun x => Classical.byContradiction (fun hx => h ⟨x,hx⟩)))

theorem two_ready (hn : 5≤n) (sol : ∃ k, Run n A id a a k) (c : On L A) (e : A≠id) :
    ∃ (B : Board) (L' : List Cell), Run n A B a a (rate n) ∧ On L' B ∧
      L'.length+2≤L.length := by
  obtain ⟨k,r⟩ := sol
  obtain ⟨i,h,ha⟩ := reached r
  obtain ⟨x,hx⟩ := moved_exists e
  let y := A x
  have iy := h _ (i.moved hx)
  have ix := h x hx
  have xy : x≠y := Ne.symm hx
  have ax : a≠x := by intro d; subst x; exact hx ha
  have ay : a≠y := fun d => ax (i (ha.trans d))
  let B := swap x y A
  have bi : Inj B := i.swap x y
  have bh : Closed n B := h.swap ix iy
  have ba : B a=a := (sw_away A ax ay).trans ha
  have bn : B≠id := by
    intro he
    have g : A=swap x y id := by rw [← he]; exact (swap_twice x y A).symm
    rw [g] at r
    exact no_single ix iy xy r
  obtain ⟨z,hz⟩ := moved_exists bn
  have iz := bh _ hz
  have ibz := bh _ (bi.moved hz)
  have az : a≠z := by intro d; subst z; exact hz ba
  have ab : a≠B z := fun d => az (bi (ba.trans d))
  have w := local_transport.2 A (whole hn) (here r.src) (here ix) (here iy) (here iz)
      (here ibz) ax ay az ab xy (Ne.symm hz)
  obtain ⟨c1,d1⟩ := peel i c hx
  obtain ⟨c2,d2⟩ := peel bi c1 hz
  exact ⟨_,_,w,c2,by omega⟩

theorem anchored (hn : 5≤n) (sol : ∃ k, Run n A id a a k) (c : On L A) :
    Run n A id a a (rate n * L.length) := by
  generalize he : L.length=t
  induction t using Nat.strongInductionOn generalizing L A with
  | ind t ih =>
    by_cases e : A=id
    · subst A; obtain ⟨_,r⟩ := sol; exact .stop r.src
    obtain ⟨B,L',w,c',d⟩ := two_ready hn sol c e
    obtain ⟨_,r⟩ := sol
    have tail := ih L'.length (by omega) ⟨_,w.reverse.trans r⟩ c' rfl
    apply (w.trans tail).weaken
    have u := Nat.mul_le_mul_left (rate n) (show L'.length+1≤t by omega)
    rw [Nat.mul_succ] at u; omega

theorem spares (hn : 5≤n) (a : Cell) :
    ∃ u v, inside n u ∧ inside n v ∧ a≠u ∧ a≠v ∧
      (n-1,n-1)≠u ∧ (n-1,n-1)≠v ∧ u≠v := by
  let r := if a.1=0 then 1 else 0
  have ar : a.1≠r := by dsimp only [r]; split <;> omega
  have sr : r≤1 := by dsimp only [r]; split <;> omega
  refine ⟨(r,0),(r,1),⟨by simp; omega,by simp; omega⟩,⟨by simp; omega,by simp; omega⟩,
    fun h => ar (congrArg Prod.fst h),fun h => ar (congrArg Prod.fst h),?_⟩
  have bad : n-1≠r := by omega
  exact ⟨fun h => bad (congrArg Prod.fst h),fun h => bad (congrArg Prod.fst h),fun h => (by decide : (0:Nat)≠1) (congrArg Prod.snd h)⟩

theorem start (hn : 5≤n) (sol : ∃ k, Run n A id a (n-1,n-1) k) (c : On L A) :
    Run n A id a (n-1,n-1) (rate n * (L.length+2)) := by
  let b := (n-1,n-1)
  by_cases same : a=b
  · subst a
    exact (anchored hn sol c).weaken (Nat.mul_le_mul_left _ (by omega))
  obtain ⟨_,r⟩ := sol
  obtain ⟨i,_,ab⟩ := reached r
  have h : A a≠a := by rw [ab]; exact Ne.symm same
  obtain ⟨u,v,hu,hv,au,av,bu,bv,uv⟩ := spares hn a
  have w := local_transport.1 A (whole hn) (here r.src) (here r.dst) (here hu)
      (here hv) same au av bu bv uv
  obtain ⟨c1,d1⟩ := peel i c h
  rw [ab] at c1 d1
  let L' := u::v::dropCell b L
  have c' : On L' (jump a b u v A) := by
    intro z hz
    by_cases e : z=u
    · subst z; simp [L']
    by_cases f : z=v
    · subst z; simp [L']
    have bad : swap a b A z≠z := by
      unfold jump at hz
      split at hz
      · rw [sw_away _ e f] at hz; exact hz
      exact hz
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (c1 z bad))))
  have tail := anchored hn ⟨_,w.reverse.trans r⟩ c'
  apply (w.trans tail).weaken
  have len : L'.length+1≤L.length+2 := by
    change (dropCell (n-1,n-1) L).length+2+1≤_
    omega
  have g := Nat.mul_le_mul_left (rate n) len
  rw [Nat.mul_succ] at g
  change rate n+rate n*L'.length≤_
  omega

end Finishing
open Finishing

theorem sparse_finish {n N : Nat} {A : Board} {a : Cell} (hn : 5 ≤ n)
    (sol : ∃ m, Run n A id a (n-1,n-1) m) (f : Nat → Cell)
    (ok : ∀ i, i<N → inside n (f i) ∧ A (f i)=f i)
    (inj : ∀ i j, i<N → j<N → f i=f j → i=j) :
    Run n A id a (n-1,n-1) (12000*n*(n*n-N+1)) := by
  obtain ⟨k,r⟩ := sol
  obtain ⟨L,sz,covered⟩ := residual f ok inj
  have c : On L A := by
    intro x h
    apply Classical.byContradiction; intro d
    obtain ⟨j,hj,eq⟩ := covered x ((reached r).2.1 x h) d
    subst x
    exact h (ok _ hj).2
  apply (start hn ⟨k,r⟩ c).weaken
  have b := Nat.mul_le_mul_left (rate n) (show L.length+2≤2*(n*n-N+1) by omega)
  rw [← Nat.mul_assoc] at b
  exact Nat.le_trans b (Nat.mul_le_mul_right _ (by unfold rate; omega))

end SlideCore
#print axioms SlideCore.Finishing.two_ready
#print axioms SlideCore.sparse_finish
