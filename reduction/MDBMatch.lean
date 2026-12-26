-- SPDX-License-Identifier: MIT
import MDVLimits
/-!
抽象见证和严格模式一一对应时，所有真实盘上的曼哈顿长度解都与见证一一对应。
不要求有见证。给出一个见证后，这恰好也是所有最短解。
-/
namespace MDBudget.Match
open MDCalls MDGrid MDVisit MDJoin Parking Belt.Reversed OptimalSearch MDFlow.Bip
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {A T C : Type} [DecidableEq T] [DecidableEq C]

structure Law (N : MDFlow.Net T C) (P : A → Prop) (encode : A → T → Bool)
    (decode : (T → Bool) → A) (xs : A → List (MDFlow.Port T C)) : Prop where
  forward : ∀ a,P a → MDFlow.Valid N (encode a) (xs a) ∧ encode a N.guard=false ∧
    decode (encode a)=a
  reverse : ∀ ρ ys, MDFlow.Valid N ρ ys → ρ N.guard=false →
    P (decode ρ) ∧ encode (decode ρ)=ρ

variable (N : MDFlow.Net T C)
def side := (layout N).n
def start := board (side N) (printing N)
def M := Geo.score (side N) (start N)
def strict (ds : List Arrow.Dir) :=
  Arrow.Moves (side N) (start N) ds (rowGoal (side N)) ∧ ds.length=M N
def shortest (ds : List Arrow.Dir) :=
  Arrow.Moves (side N) (start N) ds (rowGoal (side N)) ∧
    Exact (RealEdge (side N)) (start N) (rowGoal (side N)) ds.length
def ground := Exact (RealEdge (side N)) (start N) (rowGoal (side N)) (M N)

def write (f : A → T → Bool) (xs : A → List (MDFlow.Port T C)) (a : A) :=
  Arrow.toList (side N) (Script.send N (f a) (xs a))
def read (g : (T → Bool) → A) (ds : List Arrow.Dir) :=
  g (Script.parse N (Arrow.ofList (side N) (start N).2 ds))

theorem score : M N=amount (printing N) := (printed N).score

theorem solid : Belt.Solid (side N) (start N) := (printed N).solid

theorem scale : 25*M N≤side N*side N ∧ side N*side N≤68*M N := area_ratio N

theorem tiny : ∀ i,Geo.weight (rowGoal (side N)) (start N) i≤2 :=
  (printed N).short (printed_short N)

theorem prices {ds : List Arrow.Dir} (d : ground N) :
    shortest N ds ↔ strict N ds := by
  constructor
  · rintro ⟨p,k⟩
    exact ⟨p,Nat.le_antisymm (k.2 _ d.1) (d.2 _ k.1)⟩
  rintro ⟨p,k⟩
  exact ⟨p,k.symm ▸ d⟩

theorem path {ds : List Arrow.Dir} (q : strict N ds) : ground N := by
  refine ⟨?_,fun _ p => Geo.score_le p⟩
  rw [←q.2]
  have h := MDJoin.Follows.walk (Arrow.decode q.1)
  rwa [Arrow.of_length] at h

variable {N} {P : A → Prop} {f : A → T → Bool} {g : (T → Bool) → A}
  {xs : A → List (MDFlow.Port T C)} {a b : A} {ds : List Arrow.Dir}

namespace Law
variable (r : Law N P f g xs)

theorem send (h : P a) :
    strict N (write N f xs a) ∧ read N g (write N f xs a)=a := by
  obtain ⟨v,off,k⟩ := r.forward a h
  have w := Script.send_exact N v off
  obtain ⟨p,e⟩ := Arrow.encode w.1
  refine ⟨⟨p,?_⟩,?_⟩
  · rw [write,Arrow.to_length,score]
    exact w.2
  change Arrow.ofList (side N) (start N).2 (write N f xs a)=_ at e
  rw [read,e,Script.parse_send N v,k]

theorem back (h : strict N ds) :
    P (read N g ds) ∧ write N f xs (read N g ds)=ds := by
  let w := Arrow.ofList (side N) (start N).2 ds
  have ok : Script.ExactWord N w :=
    ⟨Arrow.decode h.1,(Arrow.of_length _ _ _).trans (h.2.trans (score N))⟩
  obtain ⟨ys,v,off,e⟩ := Script.send_parse N ok
  obtain ⟨t,k⟩ := r.reverse _ _ v off
  have u := (r.forward _ t).1
  rw [k] at u
  have y := u.unique v
  change P (g (Script.parse N w)) ∧ write N f xs (g (Script.parse N w))=_
  refine ⟨t,?_⟩
  rw [write,k,y,e]
  exact Arrow.to_of _ _ _

theorem injective (x : P a) (y : P b) (s : write N f xs a=write N f xs b) : a=b :=
  (r.send x).2.symm.trans ((congrArg (read N g) s).trans (r.send y).2)

theorem surjective (h : strict N ds) :
    ∃ a,P a ∧ write N f xs a=ds ∧ ∀ b,P b → write N f xs b=ds → b=a := by
  obtain ⟨x,e⟩ := r.back h
  exact ⟨_,x,e,fun b t k => r.injective t x (k.trans e.symm)⟩

theorem minimum (h : P a) : ground N := path N (r.send h).1

theorem exists_iff :
    (∃ ds,strict N ds) ↔ ∃ a,P a :=
  ⟨fun ⟨_,h⟩ => ⟨_,(r.back h).1⟩,fun ⟨_,h⟩ => ⟨_,(r.send h).1⟩⟩

theorem count {k : Nat} (c : Card P k) : Card (strict N) k :=
  transfer c (write N f xs) (read N g) (fun _ => r.send) (fun _ => r.back)

theorem census {k : Nat} (c : Card P k) : Arrow.Manhattan (side N) (start N)=k :=
  Card.unique (Arrow.census_card (solid N) (M N)) (r.count c)

theorem shortest_count {k : Nat} (c : Card P k) (h : P a) : Card (shortest N) k := by
  have e : shortest N=strict N := funext (fun _ => propext (prices N (r.minimum h)))
  rw [e]; exact r.count c

theorem known (h : P a) : shortest N (write N f xs a) :=
  (prices N (r.minimum h)).mpr (r.send h).1

theorem another (h : P a) :
    (∃ ds,shortest N ds ∧ ds≠write N f xs a) ↔ (∃ b,P b ∧ b≠a) := by
  constructor
  · rintro ⟨ds,q,ne⟩
    obtain ⟨b,t,e,_⟩ := r.surjective ((prices N (r.minimum h)).mp q)
    exact ⟨b,t,fun z => ne (e.symm.trans (congrArg (write N f xs) z))⟩
  rintro ⟨b,t,ne⟩
  exact ⟨_,r.known t,fun e => ne (r.injective t h e)⟩

#print axioms send
#print axioms back
#print axioms census
#print axioms another
end Law
end MDBudget.Match
