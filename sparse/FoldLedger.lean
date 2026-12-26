-- 折叠分组的静态定位账单。
import sparse.CrossPrice
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

open SharedLine (zero_total)
open Rated (Mesh cornerAt)

namespace Atlas
variable {pre post : Nat → Nat} {A : Board}
structure Valid (u : Offers (k*D) Z) (n b s J : Nat) (seq : Nat → Rated.Mixed.Pin R) (A : Board)
    (pre post : Nat → Nat) : Prop where
  board : ∀ x, x<n*n → inside n (A (square n x))
  omit : ∀ x, x<n*n → A (square n x)=corner n → u.pin x=true ∧ u.group x=2*Z
  idle : ∀ x, x<n*n → 2*Z≤u.group x → 2*n≤pre x ∧ 2*n≤post x
  moving : ∀ x, x<n*n → u.group x<2*Z →
    dist (square n x) (homeAt k D u false seq b s J x)≤pre x ∧
    dist (A (square n x)) (homeAt k D u true seq b s J x)≤post x

variable (z : Atlas k D R G Z) (u : Offers (k*D) Z) (f : Pieces (k*D) h)
    (seq : Nat → Rated.Mixed.Pin R) (fit : live k R G≤n*n)

noncomputable def ledger (ok : Valid u n b s J seq A pre post) (mesh : Mesh k b R s) (size : b≤2*R*s) (align : Aligned f) (bound : k*b<n)
    (len : N=live k R G) :
    Location (stops z.f (z.rooted u f (n*n)) z.g fit) A N where
  fromHome := front z.f k J b s seq
  toHome := back z.f k J b s seq
  out := z.grid u f n s (n*n) false
  into := z.grid u f n s (n*n) true
  pre := pre
  post := post
  init := fun _ => 0
  final := fun _ => 0
  length := Nat.le_trans (Nat.le_of_eq len) fit
  omit := by
    intro x hx cornered
    obtain ⟨pin,idle⟩ := ok.omit x hx cornered
    refine ⟨pin,?_⟩
    intro i j hi _ eq hit
    have same : date z.f k R j=date z.f k R i := eq
    have low := (keep len hi same).1
    have y := z.real.mpr (Nat.lt_of_lt_of_eq low len)
    have d := (f.equal_info (Nat.le_refl _) (u.home false x) (z.seat_ok j)
      (u.limit _) (z.group_ok j) hit).1
    omega
  work1 := z.priced u f false seq mesh size align bound J (fun _ hi => square_inside hi)
    (fun _ hi v => (ok.idle _ hi v).1) (fun _ hi v => (ok.moving _ hi v).1)
  work2 := by
    have p := z.priced u f true seq mesh size align bound J ok.board
      (fun _ hi v => (ok.idle _ hi v).2) (fun _ hi v => (ok.moving _ hi v).2)
    intro x y hx hy
    dsimp only
    rw [dist_symm]
    exact p x y hx hy

noncomputable def bill (n s : Nat) (pre post : Nat → Nat) :=
  let L := z.grid u f n s (n*n) false
  let V := z.grid u f n s (n*n) true
  total (n*n) pre + L.budget +
    (total (n*n) post + V.budget + 2*fees (z.tree u f (n*n) false) 0 (L.keys 0)*V.width)

theorem amount (ok : Valid u n b s J seq A pre post) (mesh : Mesh k b R s) (size : b≤2*R*s) (align : Aligned f) (bound : k*b<n)
    (len : N=live k R G) :
    (z.ledger u f seq fit ok mesh size align bound len).fee=z.bill u f n s pre post := by
  simp only [ledger,Location.fee,bill,zero_total,Nat.add_zero]

#print axioms amount
end Atlas
end Ticket.Fold


