-- SPDX-License-Identifier: MIT
import GridProfiles

/-!
整份局部表只按真实题面之间不同的格数选取。每个回答覆盖
至少 2^(m+1) 张盘。提问次数的上下界与单点查询完全相同。
-/
namespace Grid.Dense.Window
open Physical PuzzleLogic SwitchCost
variable {m k n : Nat} {p : Panel (width m)}

def Visible (m : Nat) (A B : Board n) :=
  ∃ d, Number (fun i => A i ≠ B i) d ∧ d ≤ 3*size m

theorem visible_iff (h : Landscape p) (t : Bits m) (w u : Point m) :
    Visible m (select p t w) (select p t u) ↔ distance w u ≤ size m := by
  have cnt := h.near t w u
  constructor
  · rintro ⟨_,num,limit⟩
    have := num.unique cnt
    omega
  intro near
  exact ⟨_,cnt,by omega⟩

theorem prefixes (w : Bits n) (l : Nat) (fit : l ≤ n) :
    ∃ f : Bits l → Bits n, (∀ x y, f x = f y → x=y) ∧ ∀ x, distance w (f x) ≤ l := by
  have for_split (r : Nat) (u : Bits (l+r)) :
      ∃ f : Bits l → Bits (l+r), (∀ x y, f x = f y → x=y) ∧
        ∀ x, distance u (f x) ≤ l := by
    refine ⟨fun x => cat x (tailPart l r u),?_,?_⟩
    · intro x y e
      simpa only [cat_head] using congrArg (headPart l r) e
    intro x
    have near := ham_upper (headPart l r u) x
    calc
      _ = distance (cat (headPart l r u) (tailPart l r u))
                     (cat x (tailPart l r u)) := by rw [cat_both]
      _ ≤ l := by rw [distance_cat,ham_refl,Nat.add_zero];exact near
  have eq : ∃ r, n = l+r := ⟨n-l,by omega⟩
  obtain ⟨r,rfl⟩ := eq
  exact for_split r w

theorem volume (pos : 0<m) (h : Landscape p) (t : Bits m) (w : Point m) :
    ∃ S : Board p.side → Prop, Number S (2^size m) ∧
      ∀ A, S A → (mask p t).fill A ∧ Visible m (select p t w) A := by
  obtain ⟨f,one,close⟩ := prefixes w (size m) (by unfold size length; omega)
  let S := fun A => ∃ x, select p t (f x) = A
  have cube : Cube (fun x => select p t (f x)) S :=
    ⟨fun x y eq => one _ _ ((h.cover t).one _ _ eq),fun x => ⟨x,rfl⟩,fun _ e => e⟩
  refine ⟨S,cube.countAll,?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨(h.cover t).ok _,(visible_iff h _ _ _).mpr (close x)⟩

def Accurate (p : Panel (width m)) (o : Oracle m) :=
  ∀ t w u, (Visible m (select p t w) (select p t u) →
      Exact p.rule (select p t u) (o t w u)) ∧
    (¬Visible m (select p t w) (select p t u) → o t w u=0)

theorem accurate_iff (h : Landscape p) (o : Oracle m) : Accurate p o ↔ o = profile p.base := by
  constructor
  · intro ok
    funext t w u
    unfold profile
    split
    · next near => exact ((ok t w u).1 ((visible_iff h _ _ _).mpr near)).unique (h.exact _ _)
    next far => exact (ok t w u).2 (fun v => far ((visible_iff h _ _ _).mp v))
  rintro rfl t w u
  rw [visible_iff h]
  exact ⟨fun near => by rw [profile,if_pos near];exact h.exact _ _,
    fun far => by rw [profile,if_neg far]⟩

#print axioms visible_iff
#print axioms volume
#print axioms accurate_iff

def succeeds (p : Panel (width m)) (o : Oracle m) (t : Bits m) (d : Plan m k) :=
  let w := d.run (o t)
  decide (o t w w = p.base)

theorem succeeds_eq (h : Landscape p) {o : Oracle m} (ok : Accurate p o)
    (t : Bits m) (d : Plan m k) : succeeds p o t d = d.wins p.base t := by
  rw [(accurate_iff h _).mp ok]
  simp only [succeeds,self,Plan.wins]

theorem solved (h : Landscape p) {o : Oracle m} (ok : Accurate p o) (t : Bits m)
    (d : Plan m k) :
    succeeds p o t d = true ↔ Within p.rule (select p t (d.run (o t))) p.base := by
  rw [succeeds_eq h ok,(accurate_iff h o).mp ok,Plan.wins,decide_eq_true_eq,(h.exact _ _).threshold,
    answer]
  omega

theorem query_bound (pos : 0<m) (o : Oracle m) (ok : Accurate (terrain m) o)
    (d : Plan m k) (always : ∀ t, succeeds (terrain m) o t d = true) : 2^m ≤ k+1 := by
  simp only [succeeds_eq (landscape pos) ok] at always
  exact Plan.lower pos (terrain m).base d always

theorem query_optimal (pos : 0<m) : ∃ d : Plan m (2^m-1),
    ∀ o, Accurate (terrain m) o → ∀ t, succeeds (terrain m) o t d = true := by
  obtain ⟨d,yes⟩ := Plan.sharp pos (terrain m).base
  exact ⟨d,fun _ ok t => (succeeds_eq (landscape pos) ok _ _).trans (yes t)⟩

def successes (p : Panel (width m)) (o : Oracle m) (ds : List (Plan m k)) (t : Bits m) :=
  Valley.hits (succeeds p o t) ds

theorem count_eq (h : Landscape p) {o : Oracle m} (ok : Accurate p o)
    (ds : List (Plan m k)) (t : Bits m) :
    successes p o ds t = Plan.countWins p.base ds t :=
  congrArg (fun f => Valley.hits f ds) (funext (succeeds_eq h ok t))

theorem random_bound (pos : 0<m) (o : Oracle m) (ok : Accurate (terrain m) o)
    (ds : List (Plan m k)) (live : 0 < ds.length)
    (a b : Nat) (chance : ∀ t, a*ds.length ≤ b*successes (terrain m) o ds t) :
    a*2^m ≤ b*(k+1) := by
  simp only [count_eq (landscape pos) ok] at chance
  exact Plan.randomized pos (terrain m).base ds live a b chance

theorem random_optimal (pos : 0<m) (k : Nat) (room : k+1 ≤ 2^m) :
    ∃ ds : List (Plan m k), ds.length = 2^m ∧
      ∀ o, Accurate (terrain m) o → ∀ t, k+1 ≤ successes (terrain m) o ds t := by
  obtain ⟨ds,size,yes⟩ := Plan.random_sharp pos k (terrain m).base room
  refine ⟨ds,size,?_⟩
  intro o ok t
  rw [count_eq (landscape pos) ok]
  exact yes t

#print axioms solved
#print axioms query_bound
#print axioms query_optimal
#print axioms random_bound
#print axioms random_optimal

end Grid.Dense.Window
