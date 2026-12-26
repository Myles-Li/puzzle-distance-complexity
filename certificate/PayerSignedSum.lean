-- SPDX-License-Identifier: MIT
-- 从任意重叠的有符号分摊，构造原模式的对称表与一组单牌表。逐牌逐轴总价正好用满预算。
import PayerSignedReserve
open Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Drift
open Wind Axis
set_option maxHeartbeats 1200000
variable {n b r : Nat} {x : Normal n} {u : List (Real n)}
  {gs : List (Offer n)} {B : Full (Number n) → Nat}

theorem collect (i : Number n) (v : Int) (f : Number n → Int)
    (atI : f i=v) (elsewhere : ∀ j,i≠j → f j=0) : tot f (labels n)=v := by
  have over (l : List (Number n)) (clean : Distinct l) (has : i∈l) : tot f l=v := by
    induction l with
    | nil => contradiction
    | cons j l ih =>
      obtain ⟨away,good⟩ := clean
      by_cases eq : i=j
      · subst j
        rw [tot,atI,flat f l (by
          intro z hz
          exact elsewhere z (by intro e; subst z;exact away hz)),Int.add_zero]
      have hit : i∈l := by simpa [eq] using has
      rw [tot,elsewhere j eq,ih good hit,Int.zero_add]
  exact over _ (clean_labels n) (complete_labels n _)

theorem join (l m : List Nat) : total (l++m)=total l+total m := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp [total,ih,Nat.add_assoc]

def rebuild (gs : List (Offer n)) (B : Full (Number n) → Nat) :=
  gs.map mirror ++ (labels n).map (refund gs B)

theorem width (ok : Ready gs b B) (hb : 1≤b) (j : Group (Number n))
    (mem : j∈rebuild gs B) : j.labels.length≤b ∧ Distinct j.labels := by
  rcases (together _ _ _).mp mem with hit|hit
  · obtain ⟨g,inside,rfl⟩ := List.mem_map.mp hit
    exact ⟨(ok.1 _ inside).1,(ok.1 _ inside).2.1⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hit
  exact ⟨hb,by simp [refund,Distinct]⟩

theorem assigned (ok : Ready gs b B) (a : Full (Number n)) :
    total ((rebuild gs B).map (fun j => OptimalSearch.charge j a))=2*B a := by
  have h : total ((labels n).map (fun i => OptimalSearch.charge (refund gs B i) a))=gap gs B a := by
    have eq : (total ((labels n).map (fun i => OptimalSearch.charge (refund gs B i) a)):Int)=
        (gap gs B a:Int) := by
      rw [cast]
      refine collect a.1 _ _ ?_ ?_
      · simp [OptimalSearch.charge,refund,forget]
      intro j ne
      simp [OptimalSearch.charge,refund,forget,ne]
    omega
  rw [rebuild,List.map_append,join,List.map_map,List.map_map]
  change spent gs a+total ((labels n).map (fun i => OptimalSearch.charge (refund gs B i) a))=2*B a
  rw [h,gap]
  have := paid ok a
  omega

theorem combined (ok : Ready gs b B) (active : Actual n x u)
    (single : ∀ i,∃ l,Road x [i] l) :
    tot (gain gs) u≤(total ((labels n).map (fun i => bill x (refund gs B i))):Int) := by
  have one (z : Real n) :
      tot (fun i => residue gs i (erase [i] z)) (labels n)=gain gs z := by
    refine collect z.1.1 _ _ ?_ ?_
    · simp [residue,erase,forget]
    intro j ne
    simp [residue,erase,forget,ne]
  rw [cast]
  refine Int.le_trans (b:=tot (fun i => tot (residue gs i) (u.map (erase [i]))) (labels n)) ?_
    (mono _ _ _ (fun i _ => credit ok active i (single i)))
  simp only [mapped]
  rw [swap (fun i z => residue gs i (erase [i] z)) (labels n) u]
  rw [replace _ _ u (fun z _ => one z)]
  exact Int.le_refl _

theorem mirrored (ok : Ready gs b B) (active : Actual n x u)
    (paths : ∀ g,g∈gs → ∃ l,Road x g.pattern l) :
    2*tot (signed x) gs=(total (gs.map (fun g => bill x (mirror g))):Int)+tot (gain gs) u := by
  have add (f : Offer n → Int) (js : List (Offer n)) :
      2*tot f js=tot (fun g => 2*f g) js := by
    induction js with
    | nil => rfl
    | cons g l ih => rw [tot,tot,Int.mul_add,ih]
  rw [add,cast,gain_as_sum,←plus]
  exact replace _ _ _ (fun g inside => (reflect active (ok.1 g inside).2.1
    (ok.1 g inside).2.2 (paths g inside)).2)
where
  gain_as_sum : tot (gain gs) u=tot (fun g => tot (turn g) u) gs := by
    exact (swap turn gs u).symm

#print axioms assigned
#print axioms combined
#print axioms mirrored
end Geo.Drift
