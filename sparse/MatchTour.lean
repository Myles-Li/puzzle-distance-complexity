-- 在共同的组号下把标签配平和逆向欧拉次序接合。所有索引从零起，未承运者统一留在末段。
import sparse.MatchPrice
import sparse.EulerBlocks
namespace MultiMatch
open SharedLine Freight
variable {M k K i j z r m x : Nat} {a b : Perm M} {T U : Tree M k}

noncomputable def back (a : Perm M) (y : Nat) :=
  if h : y<M then (a.full y h).choose else 0

theorem back_exists (a : Perm M) (hy : j<M) : back a j<M ∧ a (back a j)=j := by
  rw [back,dif_pos hy]
  exact (a.full j hy).choose_spec

theorem round_trip (a : Perm M) (hx : x<M) : back a (a x)=x := by
  have p := back_exists a (a.valid x hx)
  exact a.sep _ _ p.1 hx p.2

noncomputable def inverse (a : Perm M) : Perm M where
  get := back a
  valid := fun _ hi => (back_exists a hi).1
  sep := by
    intro i j hi hj e
    exact (back_exists a hi).2.symm.trans ((congrArg a.get e).trans (back_exists a hj).2)
  full := fun _ hi => ⟨_,a.valid _ hi,round_trip a hi⟩

def join (a b : Perm M) : Perm M where
  get := fun x => a (b x)
  valid := fun _ hi => a.valid _ (b.valid _ hi)
  sep := fun i j hi hj eq =>
    b.sep _ _ hi hj (a.sep _ _ (b.valid _ hi) (b.valid _ hj) eq)
  full := by
    intro i hi
    obtain ⟨x,hx,e⟩ := a.full i hi
    obtain ⟨y,hy,u⟩ := b.full _ hx
    exact ⟨y,hy,by dsimp only;rw [u,e]⟩

structure Stops (T U : Tree M k) (K : Nat) where
  time : Nat → Nat
  src : Nat → Nat
  dst : Nat → Nat
  order : Ordered M time
  shared : ∀ x y, x<M → y<M → T.seat 0 x=U.seat 0 y → time x=time y
  closed : Euler.Closed M src dst
  bounded : ∀ x, x<M → dst x≤K
  monotone : ∀ x y, x<M → y<M → src x≤dst y → time x≤time y

structure Manifest (g : Stops T U K) (a b : Perm M) where
  cargo : Perm M
  starts : Perm M
  ends : Perm M
  load : ∀ j, j<M → starts j=a (cargo j)
  unload : ∀ j, j<M → ends j=b (cargo j)
  routed : ∀ j, j<M → g.time (starts j)=g.time j ∧ g.time (ends j)=g.time j

def Manifest.skip {g : Stops T U K} (q : Manifest g a b) (jump : Nat → Nat → Nat)
    (first j : Nat) := if j=0 then first else jump (q.starts (j-1)) (q.ends j)

theorem plan (p : Paired T U a b) (g : Stops T U K)
    (jump : Nat → Nat → Nat) (first pitch : Nat)
    (bound : ∀ x y, x<M → y<M → g.src x≤g.dst y → jump x y≤pitch*(g.dst y-g.src x)) :
    ∃ q : Manifest g a b, total M (q.skip jump first) ≤ first+pitch*K := by
  let m := join b (inverse a)
  have group (i) (hi : i<M) : g.time i=g.time (m i) := by
    have u := back_exists a hi
    have e := p.matchGroup _ u.1
    rw [u.2] at e
    exact g.shared _ _ hi (m.valid _ hi) e
  let d := fun i => g.dst (m i)
  have closed : Euler.Closed M g.src d := by
    intro z
    rw [g.closed z]
    exact (m.total_eq (Euler.occurs g.dst z)).symm
  have grid : Euler.Clustered M K g.src d g.time := by
    refine ⟨g.order,?_,fun i hi => g.bounded _ (m.valid _ hi)⟩
    intro i j hi hj low
    rw [group _ hj]
    exact g.monotone _ _ hi (m.valid _ hj) low
  obtain ⟨ord,tick,cost⟩ := Euler.priced closed grid (fun x y => jump x (m y)) first pitch
    (fun x y hx hy => bound _ _ hx (m.valid _ hy))
  let q : Manifest g a b :=
    ⟨join (inverse a) ord,ord,join m ord,
      fun _ h => (back_exists a (ord.valid _ h)).2.symm,fun _ _ => rfl,
      fun j hj => ⟨tick _ hj,(group _ (ord.valid _ hj)).symm.trans (tick _ hj)⟩⟩
  exact ⟨q,cost⟩

theorem Manifest.common {g : Stops T U K} (q : Manifest g a b) (p : Paired T U a b)
    (j : Nat) (hj : j<M) : T.seat 0 (q.starts j)=U.seat 0 (q.ends j) := by
  rw [q.load _ hj,q.unload _ hj]
  exact p.matchGroup _ (q.cargo.valid _ hj)

theorem Manifest.guarded {g : Stops T U K} (q : Manifest g a b) (p : Paired T U a b)
    (j : Nat) (hj : j<M) (tag : T.pin (q.cargo j)=true) (e : Linked T U) :
    T.label k (q.cargo j)=T.seat k (q.starts j) ∧
    U.label k (q.cargo j)=U.seat k (q.ends j) := by
  rw [q.load _ hj,q.unload _ hj]
  have u := q.cargo.valid _ hj
  exact ⟨p.first.hold _ u tag,p.second.hold _ u (e.pin ▸ tag)⟩

theorem Manifest.shipped {g : Stops T U K} (q : Manifest g a b) (p : Paired T U a b)
    (t : Grid T) (u : Grid U) (rM : r≤M)
    {out into : Nat → Nat → Nat} {pre post init final : Nat → Nat}
    (outgoing : Fits t out pre init) (incoming : Fits u into post final) :
    total r (fun j => out (q.cargo j) (q.starts j) + into (q.cargo j) (q.ends j)) ≤
      total M pre + total M init + t.budget +
      (total M post + total M final + u.budget + 2*fees T 0 (t.keys 0)*u.width) := by
  have h := p.price t u outgoing incoming
  rw [←q.cargo.total_eq] at h
  refine Nat.le_trans (total_mono _ (g:=fun j => out (q.cargo j) (a (q.cargo j)) +
      into (q.cargo j) (b (q.cargo j))) ?_) (Nat.le_trans ?_ h)
  · intro j hj
    have l := Nat.lt_of_lt_of_le hj rM
    dsimp only
    rw [q.load j l,q.unload j l]
    omega
  · exact inc_total (N:=r) (M:=M) (f:=id) (g:=id) (fun _ _ _ _ e => e)
      (fun j hj => ⟨j,Nat.lt_of_lt_of_le hj rM,rfl⟩)
      (fun j => out (q.cargo j) (a (q.cargo j)) + into (q.cargo j) (b (q.cargo j)))

#print axioms plan
#print axioms Manifest.shipped
end MultiMatch
