-- SPDX-License-Identifier: MIT
import GridTally

/-!
由实体三循环识别每根管的唯一开关，证明开关计数和错门费用
等于按管号计算的总数。无需预设每根管恰好触发一次。
-/
namespace Grid
open TileCharge Physical
variable {k : Kit} {n j : Nat} {m : Mark} {u : Post}

def vote (k : Kit) (f : Nat → Bool) (m : Mark) :=
  k.plan.sw.active m && f (k.plan.sw.want m)

def poll (k : Kit) (f : Nat → Bool) (j : Nat) :=
  match k.post j with
  | none => 0
  | some u => (f u.Wanted).toNat

def sumOn (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | j::js => f j + sumOn f js

namespace Kit.Ready

theorem vote_iff (h : k.Ready n) (f : Nat → Bool) (hj : j ∈ k.ids)
    (mem : Upper.Unit.box m ∈ k.bank j) (code : k.post j = some u) :
    vote k f m = true ↔ m = u.bridge k.size ∧ f u.Wanted = true := by
  have owner := h.owns hj mem
  have ispost : k.raw.post (k.raw.owner m) = some u := by rw [owner]; exact code
  have want : k.plan.sw.want m = u.Wanted := Raw.wanted ispost
  rw [vote,Bool.and_eq_true,want]
  constructor
  · rintro ⟨onb,choice⟩
    have body := h.normal_body (h.post _ _ code).1 mem
    obtain ⟨t,ht,eq⟩ := h.compile.active body onb
    have same := Option.some.inj (ht.symm.trans ispost)
    rw [same] at eq
    exact ⟨eq,choice⟩
  rintro ⟨eq,choice⟩
  refine ⟨?_,choice⟩
  change k.raw.switches.active m = true
  simp only [Raw.switches,ispost]
  change decide (m.lo = u.pivot k.size) = true
  rw [eq,u.bridge_lo]
  simp

end Kit.Ready

namespace Kit.Ready

theorem poll_eq (h : k.Ready n) (f : Nat → Bool) (hj : j ∈ k.ids) :
    flaggedCount (vote k f) (boxes (k.bank j)) = poll k f j := by
  rw [poll]
  cases code : k.post j with
  | none =>
    apply count_none
    intro x mem
    simp [vote,h.no_signal hj ((boxes_spec _ _).mp mem) code]
  | some u =>
    change flaggedCount _ _ = (f u.Wanted).toNat
    cases hit : f u.Wanted with
    | false =>
      apply count_none
      intro x mem yes
      have result := (h.vote_iff f hj ((boxes_spec _ _).mp mem) code).mp yes
      have fail := result.2
      rw [hit] at fail
      contradiction
    | true =>
      have bridge := (h.post _ _ code).2.2.2
      exact count_one _ (boxes_unique (h.packed _ hj)) ((boxes_spec _ _).mpr bridge)
        ((h.vote_iff f hj bridge code).mpr ⟨rfl,hit⟩)
        (fun _ hx yes => ((h.vote_iff f hj ((boxes_spec _ _).mp hx) code).mp yes).1)

theorem polls (h : k.Ready n) (f : Nat → Bool) (js : List Nat)
    (inc : Junction.within js k.ids) :
    flaggedCount (vote k f) (collectMarks k.bank js) = sumOn (poll k f) js := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    rw [collectMarks,count_concat,sumOn,h.poll_eq f (inc _ (by simp))]
    rw [ih (fun _ hx => inc _ (List.mem_cons.mpr (.inr hx)))]

theorem body_eq (h : k.Ready n) (f : Nat → Bool) :
    flaggedCount (vote k f) k.plan.body = sumOn (poll k f) k.ids := by
  have eq := flags_reorder (vote k f) _ _ h.fresh h.all_unique h.marks
  have e : flaggedCount (vote k f) k.special = 0 := by
    apply count_none
    intro x hx
    change x ∈ [(k.plan.head false).U,(k.plan.head false).N,
      (k.plan.head true).U,(k.plan.head true).N] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      simp [vote,(h.no_head false).1,(h.no_head false).2,(h.no_head true).1,(h.no_head true).2]
  change flaggedCount _ (k.special ++ k.plan.body) = _ at eq
  rw [count_concat,e,Nat.zero_add] at eq
  exact eq.trans (h.polls f k.ids (fun _ h => h))

theorem active_eq (h : k.Ready n) :
    flaggedCount k.plan.sw.active k.plan.body = sumOn (poll k (fun _ => true)) k.ids := by
  rw [← h.body_eq]
  exact congrArg (fun v => flaggedCount v k.plan.body) (show
    k.plan.sw.active = vote k (fun _ => true) from by funext x; simp [vote])

theorem miss_eq (h : k.Ready n) (vs : List Nat) :
    k.plan.sw.distance vs k.plan.body = sumOn (poll k (fun v => decide (v ∉ vs))) k.ids :=
  h.body_eq (fun v => decide (v ∉ vs))

#print axioms poll_eq
#print axioms body_eq
#print axioms active_eq
#print axioms miss_eq

end Kit.Ready

end Grid
