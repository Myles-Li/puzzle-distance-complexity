-- SPDX-License-Identifier: MIT
-- 把双倍总预算减去对称表。每张牌的余额付给自己的单牌表，刚好覆盖反对称净费用。
import PayerSignedMirror
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n b r : Nat} {x : Normal n} {u : List (Real n)}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

def Ready (gs : List (Offer n)) (b : Nat) (B : Full (Number n) → Nat) :=
  (∀ g,g∈gs → g.pattern.length≤b ∧ Distinct g.pattern ∧ Stable g) ∧
  ∀ z,tot (fun g => toll g z) gs≤(B z.1 : Int)

def spent (gs : List (Offer n)) (a : Full (Number n)) :=
  total (gs.map (fun g => OptimalSearch.charge (mirror g) a))
def gap (gs : List (Offer n)) (B : Full (Number n) → Nat) (a : Full (Number n)) :=
  2*B a-spent gs a
def gain (gs : List (Offer n)) (z : Real n) := tot (fun g => turn g z) gs
def residue (gs : List (Offer n)) (i : Number n) (z : Face n) :=
  if z.1.1=some i then gain gs ((i,z.1.2),z.2) else 0
def refund (gs : List (Offer n)) (B : Full (Number n) → Nat) (i : Number n) : Group (Number n) :=
  ⟨[i],fun a => if a.1=some i then gap gs B (i,a.2) else 0⟩

theorem pair_cost (ok : Ready gs b B) (a : Full (Number n)) :
    (spent gs a:Int)=tot (fun g => toll g (a,true)) gs+tot (fun g => toll g (a,false)) gs := by
  rw [spent,cast,←plus]
  exact replace _ _ gs (fun g inside => Int.toNat_of_nonneg ((ok.1 g inside).2.2 _))

theorem gain_eq (gs : List (Offer n)) (a : Full (Number n)) (s : Bool) :
    gain gs (a,s)=tot (fun g => toll g (a,s)) gs-tot (fun g => toll g (a,!s)) gs := by
  rw [←minus]
  rfl

theorem paid (ok : Ready gs b B) (a : Full (Number n)) :
    spent gs a≤2*B a := by
  have := pair_cost ok a
  have h : tot (fun g => toll g (a,true)) gs≤(B a : Int) := ok.2 (a,true)
  have k : tot (fun g => toll g (a,false)) gs≤(B a : Int) := ok.2 (a,false)
  omega

theorem margin (ok : Ready gs b B) (a : Full (Number n)) (s : Bool) :
    gain gs (a,s)≤(gap gs B a:Int) := by
  have := pair_cost ok a
  have h : tot (fun g => toll g (a,s)) gs≤(B a : Int) := ok.2 (a,s)
  rw [gain_eq,gap]
  cases s <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem rebate (ok : Ready gs b B) (i : Number n) (z : Face n) :
    residue gs i z≤((refund gs B i).price z.1:Int) := by
  by_cases h : z.1.1=some i
  · simpa [residue,refund,h] using margin ok (i,z.1.2) z.2
  simp [residue,refund,h]

theorem odd (gs : List (Offer n)) (i : Number n) (q : Label n) :
    residue gs i (q,true)+residue gs i (q,false)=0 := by
  by_cases h : q.1=some i
  · simp [residue,h,gain_eq]
    omega
  simp [residue,h]

theorem credit (ok : Ready gs b B) (active : Actual n x u) (i : Number n)
    (some : ∃ l,Road x [i] l) :
    tot (residue gs i) (u.map (erase [i])) ≤ (bill x (refund gs B i):Int) := by
  have clean : Distinct [i] := by simp [Distinct]
  obtain ⟨l,p,eq,_⟩ := witness (refund gs B i) some
  have agree (q) : balance q l=balance q (u.map (erase [i])) :=
    (net (P:=[i]) p clean q).trans (active _ clean q).symm
  rw [←eq,←skew l _ (residue gs i) (odd gs i) agree,cost,List.map_map,cast]
  exact mono _ _ l (fun z _ => rebate ok i z)

#print axioms pair_cost
#print axioms margin
#print axioms credit
end Geo.Drift
