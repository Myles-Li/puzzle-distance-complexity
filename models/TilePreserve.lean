-- SPDX-License-Identifier: MIT
-- 较贵分支与另一分支合计至多共享一条首末边。若首末边都保留，删除第一次折返后还保有较贵邻格，矛盾。
import TilePatch
namespace TileNet.Plateau
open Physical TileCharge PuzzleLogic Separation
variable {n : Nat} {β p q : Pos n} {A : Board n} {w u v : List (Pos n)} {H : Prop} {a b k : Nat}

theorem same_first (t : Same 1 v u) (av : Upper β v) (corner : Corner β)
    {B C : Board n} (h : Walk β B β v C β) : ∃ p s, u=p::s ∧ atSide true p := by
  cases t with
  | next p _ => exact ⟨p,_,rfl,forced (i:=true) corner (first_edge h) (av p (by simp))⟩

theorem near_end (l : List (Pos n)) (size : 2≤l.length)
    (eq : (β::p::β::l).reverse=β::q::u) : q∈l := by
  simp only [List.reverse_cons,List.append_assoc] at eq
  have len : 2≤l.reverse.length := by simpa
  rw [←back_mem]
  cases e : l.reverse with
  | nil => rw [e] at len; contradiction
  | cons y ys =>
    rw [e] at eq len
    cases ys with
    | nil => contradiction
    | cons m ms =>
      have same : m=q := (List.cons.inj (List.cons.inj eq).2).1
      simp [same]

theorem Cut.no_both (c : Cut β A w H) (high : 6≤w.length)
    (good : Band β A w.length u) (cheap : ¬Upper β u)
    (start : ∃ p s, u=p::s ∧ atSide true p)
    (finish : ∃ q t, (β::u).reverse=β::q::t ∧ atSide true q) : False := by
  obtain ⟨p,s,rfl,a⟩ := start
  obtain ⟨q,t,e,b⟩ := finish
  have len : 4≤(p::s).length := by
    by_cases short : (p::s).length<w.length
    · have gap := (c.spec.gap _ good.1 short).1
      omega
    omega
  cases s with
  | nil => contradiction
  | cons r xs =>
    have h := (move_iff c.spec.blank _).mp good.1
    have tip := leaf c.spec.corner (c.thin _ good) cheap a (by simp)
    have same := tip r (by simp) (second_edge h)
    subst r
    have hi := good.2
    simp only [List.length_cons] at hi len
    have away := c.avoid ⟨β,drop h⟩ (by omega)
    exact away q (List.mem_cons_of_mem _ (near_end xs (by omega) e)) b

theorem Cut.boundary (c : Cut β A w H) (high : 6≤w.length)
    (left : Band β A w.length v) (right : Band β A w.length u)
    (exp : Upper β v) (cheap : ¬Upper β u)
    (first : Same (a+1) (β::v) (β::u))
    (last : Same (b+1) (β::v).reverse (β::u).reverse) : a+b≤1 := by
  have g := (move_iff c.spec.blank _).mp left.1
  have h := (move_iff c.spec.blank _).mp right.1
  obtain ⟨x,back,eqx,_⟩ := g.reverse
  obtain ⟨y,_,eqy,_⟩ := h.reverse
  rw [← eqx,← eqy] at last
  have tip := fun p => leaf (v:=p) c.spec.corner (c.thin _ right) cheap
  have lim := c.overlap (.inl g) left.2 exp (same_tail first) tip
  have rev : ∀ p, atSide true p → p∈β::y → Leaf β p β y := by
    intro p loc mem q hit
    rw [eqy,back_mem] at mem hit
    exact tip p loc mem q hit
  have n := congrArg List.length eqx
  simp only [List.length_cons,List.length_reverse] at n
  have m := left.2
  have upper := upper_reverse eqx exp
  have lim' := c.overlap (.inr back) (by omega) upper (same_tail last) rev
  by_cases small : a+b≤1
  · exact small
  obtain rfl : a=1 := by omega
  obtain rfl : b=1 := by omega
  have open' := same_first (same_tail first) exp c.spec.corner g
  obtain ⟨q,t,eq,z⟩ := same_first (same_tail last) upper c.spec.corner back
  exact False.elim (c.no_both high right cheap open' ⟨q,t,by rw [← eqy,eq],z⟩)

theorem Cut.edit (c : Cut β A w H) (high : 6≤w.length) (small : k+2≤w.length)
    (trail : Reach w (Band β A w.length) (Change β k) u) : u.length=w.length := by
  refine c.all_same ?_ trail
  rintro v u l r ⟨a,b,_,_,size,_,first,last⟩ exp
  apply Classical.byContradiction
  intro cheap
  have full := c.expensive l exp
  have sum := c.boundary high l r exp cheap first last
  omega

#print axioms Cut.boundary
#print axioms Cut.edit
end TileNet.Plateau

