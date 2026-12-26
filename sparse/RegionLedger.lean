-- 双端代价账。实际提议只需向自己的基准点收费，分层余额由原盘统计量支付。
import sparse.RegionPrice
namespace Ticket.Offers
open SlideCore SharedGrid Freight MultiMatch Rated
open SharedLine (total zero_total total_change)
variable {k W G i j t x y r l M h K b s R N J P n c H a : Nat}
  {p q : Cell} {src : Nat → Cell} {base pre post : Nat → Nat} {A : Board}

structure Valid (u : Offers k G) (n b s J : Nat) (seq : Nat → Season R) (A : Board)
    (pre post : Nat → Nat) : Prop where
  board : ∀ x, x<n*n → inside n (A (square n x))
  omit : ∀ x, x<n*n → A (square n x)=corner n → u.pin x=true ∧ u.group x=2*G
  idle : ∀ x, x<n*n → 2*G≤u.group x → 2*n≤pre x ∧ 2*n≤post x
  moving : ∀ x, x<n*n → u.group x<2*G →
    dist (square n x) (u.homeAt false seq b s J x)≤pre x ∧
    dist (A (square n x)) (u.homeAt true seq b s J x)≤post x

variable (u : Offers k G) (z : Full k W G) (f : Pieces k h)
    (seq : Nat → Season R) (fit : live k W G≤n*n)

def ledger (ok : Valid u n b s J seq A pre post) (mesh : Mesh k b R s) (bound : k*b<n)
    (len : N=live k W G) :
    Location ((u.rooted z f (n*n)).stops z fit) A N where
  fromHome := front k W J b s seq
  toHome := backSide k W J b s seq
  out := u.grid z f n b (n*n) false
  into := u.grid z f n b (n*n) true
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
    have same : stamp k W G j=stamp k W G i := eq
    have low := (keep z len hi same).1
    have y := z.real.mpr (Nat.lt_of_lt_of_eq low len)
    have d := (f.equal_info (Nat.le_refl _) (u.home false x) (z.seat_ok j)
      (u.limit _) (z.group_ok j) hit).1
    omega
  work1 := u.priced z f false seq mesh bound J (fun _ hi => square_inside hi)
    (fun _ hi v => (ok.idle _ hi v).1) (fun _ hi v => (ok.moving _ hi v).1)
  work2 := by
    have p := u.priced z f true seq mesh bound J ok.board
      (fun _ hi v => (ok.idle _ hi v).2) (fun _ hi v => (ok.moving _ hi v).2)
    intro x y hx hy
    dsimp only
    rw [dist_symm]
    exact p x y hx hy

def bill (n b : Nat) (pre post : Nat → Nat) :=
  let L := u.grid z f n b (n*n) false
  let V := u.grid z f n b (n*n) true
  total (n*n) pre + L.budget +
    (total (n*n) post + V.budget + 2*fees (u.tree z f (n*n) false) 0 (L.keys 0)*V.width)

theorem amount (ok : Valid u n b s J seq A pre post) (mesh : Mesh k b R s) (bound : k*b<n)
    (len : N=live k W G) :
    (u.ledger z f seq fit ok mesh bound len).fee=u.bill z f n b pre post := by
  simp only [ledger,Location.fee,bill,zero_total,Nat.add_zero]

#print axioms amount
end Ticket.Offers
