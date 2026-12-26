-- SPDX-License-Identifier: MIT
import RootCount

/-!
普通交口的粗费用估计。覆盖 n 个尚未接入的管，每个按 4D-1 计价，
每次取一个跨割分量再加 4D-6。每次至多接入三条新管。
-/
namespace Physical
open TileCharge

variable {d : RootPlan} {u : Junction.Tubes} {cs : Junction.Gaps} {c : Junction.Gap}

def RootPlan.unit (d : RootPlan) := 4*d.D-1
def RootPlan.margin (d : RootPlan) := 4*d.D-6

theorem RootPlan.formula (d : RootPlan) :
    d.fixed = d.unit*(3*d.t) + d.margin*d.t := by
  have e : d.rate = d.unit*3 + d.margin := by
    unfold RootPlan.rate RootPlan.unit RootPlan.margin RootPlan.D
    have := d.large
    omega
  rw [RootPlan.fixed,e,Nat.add_mul,Nat.mul_assoc]

theorem PriceList.many (pay : PriceList d c) : 2 ≤ c.arms.length ∧ c.arms.length ≤ 4 := by
  rcases pay with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨_,_,eq,_⟩ <;> omega

theorem PriceList.value (pay : PriceList d c) :
    d.unit*(c.arms.length-1) + d.margin ≤ c.size := by
  have h : 2 ≤ d.D := by
    have := d.large
    unfold RootPlan.D
    omega
  unfold RootPlan.unit RootPlan.margin
  rcases pay with ⟨eq,lo⟩ | ⟨eq,lo⟩ | ⟨_,_,eq,lo⟩
  · rw [eq]
    simp
    omega
  · rw [eq]
    simp
    omega
  · rw [eq]
    unfold RootPlan.rate at lo
    simp
    omega

theorem aggregate (du : Junction.distinct u) (link : Junction.linked u cs)
    (pay : ∀ c, c ∈ cs → PriceList d c) (n : Nat) (fuel : cs.length ≤ n) :
    ∃ k, u.length ≤ 3*k ∧ d.unit*u.length + d.margin*k ≤ Junction.charge cs := by
  induction n generalizing u cs with
  | zero =>
    by_cases eq : u = []
    · subst u
      exact ⟨0,by simp,by simp⟩
    obtain ⟨c,hc,_⟩ := link u (fun _ a => a) eq
    obtain ⟨r,l,_⟩ := Junction.take_one hc
    omega
  | succ n ih =>
    by_cases eq : u = []
    · subst u
      exact ⟨0,by simp,by simp⟩
    obtain ⟨c,hc,cross⟩ := link u (fun _ a => a) eq
    obtain ⟨r,l,sum,del⟩ := Junction.take_one hc
    obtain ⟨du',_,_,hit⟩ := Junction.removal (l := c.arms) du
    have link' := Junction.linked_after du link del
    obtain ⟨k,le,tot⟩ := ih du' link' (fun x hx => pay _ ((del x).mpr (.inr hx))) (by omega)
    have bound := hit cross.2
    have two := (pay _ hc).many
    have cost := (pay _ hc).value
    have sub := Nat.mul_le_mul_left d.unit
      (show u.length ≤ (Junction.unvisited u c.arms).length + (c.arms.length-1) by omega)
    rw [Nat.mul_add] at sub
    refine ⟨k+1,by omega,?_⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega

variable {k : Nat} {β : Pos k} {B : Board k} {s vis : List Cell}
variable {a : Zone} {zs os es ss : Zones}

theorem RootStatic.different (h : RootStatic d β B) (i : Bool) :
    d.P ≠ d.Q i ∧ d.Q i ≠ d.Q (!i) ∧ d.P ∉ d.rest ∧ d.Q i ∉ d.rest := by
  have dp := h.distinct
  simp only [RootPlan.ids,Junction.distinct,List.mem_cons,not_or] at dp
  cases i <;> simp only [Bool.not_false,Bool.not_true] <;>
    exact ⟨by omega,by omega,dp.1.2.2,by first | exact dp.2.1.2 | exact dp.2.2.1⟩

theorem RootStatic.tail_info (h : RootStatic d β B) :
    Junction.distinct d.rest ∧ Junction.within d.rest d.ids ∧ d.rest.length+1 = 3*d.t := by
  have count := h.total
  simp only [RootPlan.ids,List.length_cons] at count
  exact ⟨h.distinct.2.2.2,fun i hi => by simp [RootPlan.ids,hi],by omega⟩

theorem RootStatic.remaining_info (h : RootStatic d β B) (i : Bool) :
    Junction.distinct (d.remaining i) ∧ Junction.within (d.remaining i) d.ids ∧
    (d.remaining i).length = 3*d.t ∧ d.P ∉ d.remaining i ∧ d.Q i ∉ d.remaining i := by
  have ai := h.different i
  have aj := h.different (!i)
  refine ⟨⟨aj.2.2.2,h.tail_info.1⟩,?_,h.tail_info.2.2,?_,?_⟩
  · intro j hj
    cases i <;> simp [RootPlan.ids,RootPlan.remaining] at hj ⊢ <;>
      rcases hj with eq | tail <;> simp_all
  · simp [RootPlan.remaining,aj.1,ai.2.2.1]
  · simp [RootPlan.remaining,ai.2.1,ai.2.2.2]

theorem Groups.prices (g : Groups d s a zs os es ss) :
    ∀ c, c ∈ os.map Zone.gap → PriceList d c := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact (g.main z hz).price

theorem Groups.low (g : Groups d s a zs os es ss)
    (du : Junction.distinct u) (link : Junction.linked u (os.map Zone.gap))
    (num : 3*d.t ≤ u.length + 1) : d.fixed ≤ money os + d.unit := by
  obtain ⟨n,le,tot⟩ := aggregate du link g.prices _ (Nat.le_refl _)
  have t := Nat.mul_le_mul_left d.margin (show d.t ≤ n by omega)
  have u' := Nat.mul_le_mul_left d.unit num
  rw [Nat.mul_add,Nat.mul_one] at u'
  rw [RootPlan.formula]
  unfold money
  omega

theorem Groups.high (g : Groups d s a zs os es ss)
    (du : Junction.distinct u) (link : Junction.linked u (os.map Zone.gap))
    (num : 3*d.t + 1 ≤ u.length) :
    d.fixed + d.unit + d.margin ≤ money os := by
  obtain ⟨n,le,tot⟩ := aggregate du link g.prices _ (Nat.le_refl _)
  have t := Nat.mul_le_mul_left d.margin (show d.t+1 ≤ n by omega)
  have u' := Nat.mul_le_mul_left d.unit num
  rw [Nat.mul_add,Nat.mul_one] at u' t
  rw [RootPlan.formula]
  unfold money
  omega

#print axioms aggregate
#print axioms Groups.low
#print axioms Groups.high

end Physical
