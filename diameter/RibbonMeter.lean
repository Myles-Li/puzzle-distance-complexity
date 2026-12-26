-- SPDX-License-Identifier: MIT
-- 证明脚本中的实际重排没有复制待办项，每次替换的队列长度也与端口变换一致。
import RibbonLedger
namespace Weave
open ArcNet RibbonLayout Wire
variable {X C A : Type} {j : Job X C} {t c i : Nat} {p : Tip C} {z x y : Tag C}
    {w l r : List (Band C)} {v : Band C}

theorem count_pairs (xs : List (Item A C)) : (pairs xs).length=xs.length :=
  List.length_map _ _

theorem count_start {xs : List (Item A C)} (a : Cut xs l v r) :
    (pairs xs).length = (a.item.p :: (pairs a.left ++ pairs a.right)).length := by
  have e := congrArg List.length a.exact
  simp only [List.length_cons,List.length_append,count_pairs] at e ⊢
  omega

theorem count_keep [DecidableEq A] (l r : List (Item A C)) (x : Item A C) :
    (pairs l ++ pairs r).length = (pairs (remains l x r)).length := by
  simp [count_pairs,remains,goods]

theorem count_cross (i : Nat) (l r : List (Item (Site A) C)) (x : Item (Site A) C) :
    (Fork.vertical x.p (pairs l ++ pairs r)).length = (pairs (spread i l x r)).length := by
  rw [Plan.five_len]
  simp only [count_pairs,spread,goods,fan,List.length_append,List.length_map,
    List.length_cons,List.length_nil]
  omega

def Safe (b : Closed j w t c) := letI := b.eq; b.book.code.Tight
def Kept (b : Open j w t c p z) := letI := b.eq; b.book.code.Tight

theorem Safe.resize {b : Closed j w t c} (ok : Safe b)
    {w' : List (Band C)} {t' c' : Nat} (ew : w = w') (et : t = t') (ec : c = c') :
    Safe (b.resize ew et ec) := by
  subst w' t' c'
  exact ok

theorem Kept.resize {b : Open j w t c p z} (ok : Kept b)
    {w' : List (Band C)} {t' c' : Nat} (ew : w = w') (et : t = t') (ec : c = c') :
    Kept (b.resize ew et ec) := by
  subst w' t' c'
  exact ok

theorem Safe.connect {b : Closed j (l ++ v::r) t c} (ok : Safe b) :
    Kept b.connect := by
  letI := b.eq
  let a := divide b.book.lines l v r b.book.spec
  exact ⟨⟨ok,count_start a⟩,count_keep a.left a.right a.item⟩

theorem Kept.finish {b : Open j w t c p z} (ok : Kept b) (q : Bundle (Firm j.u j.cs) p (.cap z)) :
    Safe (b.finish q) := ok

theorem Safe.push {b : Closed j (l ++ v::r) t c} (ok : Safe b)
    (q : Bundle (Firm j.u j.cs) (.cap v.1) (.cap v.2)) : Safe (b.push q) :=
  ok.connect.finish q

theorem Kept.extend {b : Open j (l ++ v::r) t c p z} (ok : Kept b) (i : Nat)
    (h : Bundle (Firm j.u j.cs) p (.pivot i)) : Kept (b.extend i h) := by
  letI := b.eq
  let a := divide b.book.lines l v r b.book.spec
  exact ⟨⟨ok,count_start a⟩,count_cross i a.left a.right a.item⟩


theorem four_count (h : i < j.cs.length)
    (e : Connected j.u j.cs (.cap x) (.cap (.wing i 3)))
    {b : Closed j (l ++ (splitKeys i (x,y) ++ r)) t c} (ok : Safe b) :
    Safe (closeFour h e b) := by
  have q := Safe.push (l:=l) (v:=(x,.wing i 3))
    (r:=(.wing i 3,.wing i 2)::(.wing i 2,.wing i 1)::
        (.wing i 1,.wing i 0)::(.wing i 0,y)::r) ok (road_bundle e)
  exact ((q.push (inner_bundle h 2)).push (inner_bundle h 1)).push (inner_bundle h 0)

theorem row_count (l r : List (Band C)) (h : Roll (Connected j.u j.cs) i p z r)
    {b : Open j (l ++ r) t c p z} (ok : Kept b) : Safe (runRow l r h b) := by
  induction r generalizing l i p c with
  | nil => rw [runRow]; exact ok.finish _
  | cons v r ih =>
    obtain ⟨x,y⟩ := v
    rw [runRow]
    have h0 := roll_cons h
    have q := (ok.extend i (road_bundle h0.1)).resize
      (List.append_assoc l (splitKeys i (x,y)) r).symm rfl rfl
    have z := ih _ h0.2.2 q
    have u := four_count (l:=l) (r:=lower (i+1) r) (y:=y)
      (road_index j.schedule h0.1) h0.2.1 (z.resize (List.append_assoc ..) rfl rfl)
    exact u.resize rfl (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)

theorem sweep_count (s : Ribbon.Script)
    (h : Sweep (Connected j.u j.cs) i s w) {b : Closed j w t c}
    (ok : Safe b) : Safe (run s h b) := by
  induction s generalizing w i t c with
  | done => rw [run]; exact ok.resize _ _ _
  | place n m s ih =>
    rw [run]
    let a := Ribbon.Stage.sectionAt w n m (width h)
    have x := divide_sweep h a
    have phase := row_count _ _ x.1 (ok.resize a.exact rfl rfl).connect
    have z := ih x.2 phase
    exact z.resize rfl
      (by rw [a.rsize,Ribbon.Script.lines,Ribbon.Script.boxes]; omega)
      (by rw [a.rsize,Ribbon.Script.boxes]; omega)


theorem Safe.finish {b : Closed j [] t c} (ok : Safe b) : b.finish.q.plan.Tight := by
  letI := b.eq
  refine ⟨ok,?_⟩
  change (pairs b.book.lines).length = 0
  rw [count_pairs,empty_keys b.book.spec]
  rfl

open DirectedTRVB Bosboom Ribbon
variable [DecidableEq X] [DecidableEq C]
    (f : Formula X C) (xs : Enum X) (cs : Enum C) (x : X) (j₀ : C)
theorem start_count (h : RibbonLayout.Frame.Used f) : Safe (ready f xs cs x j₀ h) := by
  refine ⟨True.intro,?_⟩
  change (constraints f cs).length = (pairs (prepare f xs cs)).length
  rw [constraints_len,count_pairs,prepare,List.length_map,←slots_len]
  exact (RibbonLayout.Frame.listSize f xs cs).symm

theorem and_tight {P Q : Prop} (x : P∧Q) (q : P → Q → Joined j t c)
    (h : ∀ p r, (q p r).q.plan.Tight) :
    (And.casesOn (motive := fun _ => Joined j t c) x q).q.plan.Tight := by
  cases x
  exact h _ _

theorem compiled_count (h : RibbonLayout.Frame.Used f) :
    (compiled f xs cs x j₀ h).q.plan.Tight := by
  have k := sweep_count (script f xs cs) (guiding f xs cs x j₀) (start_count f xs cs x j₀ h)
  unfold compiled
  dsimp only
  apply and_tight
  intro _ _
  apply and_tight
  intro _ _
  apply and_tight
  intro a b
  exact (k.resize (t':=(slots cs).seq.length+4*(grid f xs cs).length)
    (c':=(grid f xs cs).length) rfl (by rw [Nat.zero_add,a,b]) (by rw [Nat.zero_add,b])).finish

end Weave

namespace AIG.Frame
open DirectedTRVB
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)

theorem compact : (blueprint d is gs z).q.plan.Tight :=
  Weave.compiled_count (formula d) (inputs is gs z) (AIG.constraints is gs)
    (anchor z) AIG.first (RibbonLayout.Frame.inhabitedPositive (cnf d))

theorem quartic {S n t c m : Nat} (a : S ≤ (t+c)*(n+4*c)) (h : n=m)
    (e : t=m+4*c) (bound : 2*c+m≤m*m) : S ≤ 5*((m*m)*(m*m)) := by
  have l : 2*(t+c)≤5*(m*m) := by omega
  have r : n+4*c≤2*(m*m) := by omega
  have mid := Nat.mul_le_mul l r
  rw [Nat.mul_assoc 2, Nat.mul_assoc 5, Nat.mul_left_comm (m*m),←Nat.mul_assoc 5 2] at mid
  omega

theorem scans_quartic :
    let m := AIG.ports is gs
    (blueprint d is gs z).q.plan.scans ≤ 5*((m*m)*(m*m)) := by
  have sz : (Bosboom.constraints (formula d) (AIG.constraints is gs)).length =
      AIG.ports is gs := by
    rw [Bosboom.constraints_len,(AIG.sizes is gs).2,AIG.ports]
    omega
  have step {t c m q : Nat} (h : t=m+4*q) (r : c=q) (s : 2*q+m≤m*m) :
      t=m+4*c ∧ 2*c+m≤m*m := by subst c; exact ⟨h,s⟩
  have h := exact_plan d is gs z
  have ok := step h.1 h.2 (columns_bound d is gs z)
  exact quartic ((blueprint d is gs z).q.plan.scans_le (compact d is gs z)) sz ok.1 ok.2
end AIG.Frame
#print axioms AIG.Frame.compact
#print axioms AIG.Frame.scans_quartic



