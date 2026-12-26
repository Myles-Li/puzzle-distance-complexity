-- SPDX-License-Identifier: MIT
import GridDescent

/-!
标准滑块补全族中的精确地形。邻点指完整题面恰有三格不同，
目标函数是该完整置换在普通滑步下到固定目标的真实距离。
这里不把改变补全方案当作一次合法滑步。
-/
namespace Grid.Valley
open TileCharge PuzzleLogic SwitchCost Physical
variable {m : Nat} {p : Panel (width m)}

def select (p : Panel (width m)) (t : Bits m) (w : Bits (TripleSize m)) := p.board (key t w)
def span (p : Panel (width m)) (t : Bits m) := candidates p.board (suffix t false)

def mask (p : Panel (width m)) (t : Bits m) : Offer :=
  ⟨p.side,p.blank,p.base,Offer.format (select p t (zeros _)) (select p t (ones _))
    (locations p.side)⟩

theorem left (p : Panel (width m)) (t : Bits m) :
    (mask p t).left = select p t (zeros _) := by
  funext x
  exact congrArg Prod.fst (Offer.lookup _ (select p t (ones _)) _ x (in_locations x))

theorem right (p : Panel (width m)) (t : Bits m) :
    (mask p t).right = select p t (ones _) := by
  funext x
  exact congrArg Prod.snd (Offer.lookup (select p t (zeros _)) _ _ x (in_locations x))

theorem fill (p : Panel (width m)) (t : Bits m) : (mask p t).fill = span p t := by
  unfold Offer.fill
  rw [left,right]
  rfl

theorem cube (h : Complete p) (t : Bits m) : Cube (select p t) (span p t) :=
  p.gates.cube (suffix t false) (fun _ => closedPerm (h.reaches _))

theorem legal (h : Complete p) (t : Bits m) : (mask p t).Legal (TripleSize m) := by
  refine ⟨p.corner,?_,Offer.position _ _ _,?_,?_,?_,?_⟩
  · change p.base+2*TripleSize m ≤ 2*(p.side*p.side)
    have := h.small.1
    unfold width at this
    omega
  · simp [mask,Offer.format]
  · rw [fill]
    exact (cube h t).countAll
  · rw [left,right]
    exact p.gates.size _
  rw [fill]
  intro A ok
  obtain ⟨w,rfl⟩ := (cube h t).onto A ok
  exact h.endpoints.2 _ (h.cube.ok (key t w))

theorem locality (p : Panel (width m)) (t : Bits m) (w u : Bits (TripleSize m)) :
    Number (fun x => select p t w x ≠ select p t u x) (3*distance w u) := by
  have e := changed p.gates (key t w) (key t u)
  rw [key,key,full,full,distance_cat,ham_refl] at e
  exact e

theorem neighbor (p : Panel (width m)) (t : Bits m) (w u : Bits (TripleSize m)) :
    Nearby (select p t w) (select p t u) ↔ distance w u = 1 := by
  rw [select,select,Grid.adjacent_iff p.gates,key,key,full,full,distance_cat,
    ham_refl,Nat.add_zero]

def answer (k : Nat) (t : Bits m) (w : Bits (TripleSize m)) := k+2*value t w

theorem exact_answer (h : Complete p) (v : p.Valid (Holds (script m))) (t : Bits m)
    (w : Bits (TripleSize m)) :
    Exact p.rule (select p t w) (answer p.base t w) := by
  have yes : Feasible (Holds (script m)) :=
    ⟨full (copies t) t false,zeros 0,(supported _ _ _ _).mpr (.inr rfl)⟩
  exact ((h.standard v).exact yes (key t w) (value t w)).mpr (charge w t)

theorem optimum (h : Complete p) (v : p.Valid (Holds (script m))) (t : Bits m)
    (A : Board p.side) (ok : span p t A) :
    Within p.rule A p.base ↔ A = select p t (copies t) := by
  obtain ⟨w,rfl⟩ := (cube h t).onto A ok
  rw [(exact_answer h v t w).threshold]
  constructor
  · intro cheap
    unfold answer at cheap
    exact congrArg (select p t) ((unique t w).mp (by omega))
  intro e
  have eq := (cube h t).one _ _ e
  rw [answer,(unique t w).mpr eq,Nat.mul_zero,Nat.add_zero]
  exact Nat.le_refl _

#print axioms legal
#print axioms locality
#print axioms exact_answer
#print axioms optimum

def FalseMinimum (a : Offer) (A : Board a.n) := ∃ k, a.K < k ∧ Exact a.rule A k ∧
  ∀ B, a.fill B → Nearby A B → ¬ Within a.rule B k

theorem minimum_iff (h : Complete p) (v : p.Valid (Holds (script m))) (t : Bits m)
    (w : Bits (TripleSize m)) :
    FalseMinimum (mask p t) (select p t w) ↔ Pit t w ∧ value t w ≠ 0 := by
  unfold FalseMinimum
  rw [fill]
  have here := exact_answer h v t w
  constructor
  · rintro ⟨k,over,atK,strict⟩
    have eq := here.unique atK
    change p.base < k at over
    constructor
    · intro u step
      have no := strict (select p t u) ((cube h t).ok u) ((neighbor _ _ _ _).mpr step)
      have cmp : ¬answer p.base t u ≤ k := fun le =>
        no ((exact_answer h v t u).threshold.mpr le)
      unfold answer at eq cmp
      omega
    unfold answer at eq
    omega
  rintro ⟨pit,nonzero⟩
  refine ⟨_,?_,here,?_⟩
  · change p.base < answer p.base t w
    unfold answer
    omega
  intro B ok edge small
  obtain ⟨u,rfl⟩ := (cube h t).onto B ok
  have less := pit u ((neighbor _ _ _ _).mp edge)
  have cmp := (exact_answer h v t u).threshold.mp small
  unfold answer at cmp
  omega

theorem number (h : Complete p) (v : p.Valid (Holds (script m))) (t : Bits m) :
    Number (fun A => (mask p t).fill A ∧ FalseMinimum (mask p t) A) (2^m-1) := by
  rw [fill]
  exact ((cube h t).parsimonious (minimum_iff h v t) _).mpr (traps t)

theorem trap_price (h : Complete p) (v : p.Valid (Holds (script m))) (t : Bits m)
    (A : Board p.side) (ok : (mask p t).fill A) (low : FalseMinimum (mask p t) A) :
    Exact p.rule A (p.base+2) ∧
      ∀ B, (mask p t).fill B → Nearby A B → Exact p.rule B (p.base+4) := by
  rw [fill] at ok ⊢
  obtain ⟨w,rfl⟩ := (cube h t).onto A ok
  obtain ⟨x,ne,rfl⟩ := (false_pits _ _).mp ((minimum_iff h v t w).mp low)
  obtain ⟨cost,step⟩ := valley ne
  constructor
  · have e := exact_answer h v t (copies x)
    rw [answer,cost] at e
    exact e
  intro B good edge
  obtain ⟨u,rfl⟩ := (cube h t).onto B good
  have e := exact_answer h v t u
  rw [answer,step u ((neighbor _ _ _ _).mp edge)] at e
  exact e

#print axioms minimum_iff
#print axioms number
#print axioms trap_price

end Grid.Valley
