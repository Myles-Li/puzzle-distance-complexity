-- 只要某层命中而下一层失配，下一层的收费就能支付两基准点的距离。
import sparse.RegionDistance
namespace Ticket.Offers
open SlideCore SharedGrid Freight MultiMatch Rated
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
    {p q : Cell} {src : Nat → Cell} {base : Nat → Nat}
    (u : Offers k G) (z : Full k W G) (f : Pieces k h) (post : Bool)
    (seq : Nat → Season R)

def homeAt (b s J x : Nat) := Ticket.beacon post b s J seq (u.group x) (u.spot post x)

theorem tax_one (i : Nat) (ih : i≤h)
    (neq : (u.tree z f M post).label i x≠(u.tree z f M post).seat i y) :
    f.allowance b n i ≤ tax (u.grid z f n b M post) x y := by
  let a := u.tree z f M post
  have e := value_below (F:=fun j =>
    f.allowance b n j * if a.label j x=a.seat j y then 0 else 1) i (show i<h+1 by omega)
  dsimp only [a] at e
  rw [if_neg neq,Nat.mul_one] at e
  exact e

theorem price_match (mesh : Mesh k b R s) (J : Nat)
    (real : u.group x<2*G)
    (ih : i≤h)
    (eq : (u.tree z f M post).label i x=(u.tree z f M post).seat i y)
    (step : i=h ∨ (u.tree z f M post).label (i+1) x≠(u.tree z f M post).seat (i+1) y) :
    dist (u.homeAt post seq b s J x) (landing post k W b s J seq y) ≤
      tax (u.grid z f n b M post) x y := by
  obtain ⟨e,r⟩ := f.equal_info ih (u.home post x) (z.seat_ok y)
    (u.limit x) (z.group_ok y) eq
  have ry := z.real.mp (e ▸ real)
  rw [landed z post b s J seq ry,homeAt,e]
  have loc := r real
  rcases step with atEnd|next
  · subst i
    rw [f.bottom,f.bottom] at loc
    rw [loc]
    simp only [dist,Nat.sub_self,Nat.zero_add]
    exact Nat.zero_le _
  have lt : i<h := by
    by_cases full : i=h
    · subst i
      rw [f.bottom,f.bottom] at loc
      exact False.elim (next (by dsimp only [tree];rw [e,loc]))
    omega
  have price := u.tax_one z f post (b:=b) (n:=n) _ lt next
  rw [Pieces.allowance,if_neg (by omega : i+1≠0)] at price
  exact Nat.le_trans (region_distance f mesh ih (label_ok seq J _ _) (label_ok seq J _ _) loc)
    price

theorem last_hit {L : Nat → Prop} (root : L 0) (h : Nat) :
    ∃ i, i≤h ∧ L i ∧ (i=h ∨ ¬L (i+1)) := by
  induction h with
  | zero => exact ⟨0,Nat.le_refl _,root,Or.inl rfl⟩
  | succ h ih =>
    by_cases yes : L (h+1)
    · exact ⟨_,Nat.le_refl _,yes,Or.inl rfl⟩
    obtain ⟨i,le,ok,stop⟩ := ih
    refine ⟨i,by omega,ok,Or.inr ?_⟩
    rcases stop with eq|done
    · exact eq.symm ▸ yes
    exact done

theorem priced (mesh : Mesh k b R s) (fit : k*b<n) (J : Nat)
    (valid : ∀ x, x<M → inside n (src x))
    (free : ∀ x, x<M → 2*G≤u.group x → 2*n≤base x)
    (placed : ∀ x, x<M → u.group x<2*G → dist (src x) (u.homeAt post seq b s J x)≤base x) :
    Fits (u.grid z f n b M post) (fun x y => dist (src x) (landing post k W b s J seq y))
      base (fun _ => 0) := by
  intro x y hx _
  rw [Nat.add_zero]
  have high := dist_cap (valid x hx) (inside_landing z post J seq mesh fit y)
  by_cases real : u.group x<2*G
  · by_cases root : (u.tree z f M post).label 0 x=(u.tree z f M post).seat 0 y
    · obtain ⟨i,ih,eq,step⟩ := last_hit (L:=fun i =>
        (u.tree z f M post).label i x=(u.tree z f M post).seat i y) root h
      exact Nat.le_trans (tri _ _ _) (Nat.add_le_add (placed x hx real)
        (u.price_match z f post seq mesh J real ih eq step))
    have price : 2*n ≤ tax (u.grid z f n b M post) x y :=
      u.tax_one z f post 0 (Nat.zero_le _) root
    exact Nat.le_trans high (Nat.le_trans price (Nat.le_add_left _ _))
  exact Nat.le_trans high (Nat.le_trans (free _ hx (by omega)) (Nat.le_add_right _ _))

#print axioms priced
end Ticket.Offers
