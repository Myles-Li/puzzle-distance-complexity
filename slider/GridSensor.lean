-- SPDX-License-Identifier: MIT
import GridBlur

/-!
任意固定分母的读数表。局部表的最坏绝对误差小于一步时，
自适应提问的确定性与有限随机界均与精确表相同。
-/
namespace Grid.Dense.Blur
open Physical PuzzleLogic SwitchCost Window
variable {m k a b : Nat} {p : Panel (width m)}

def Fits (p : Panel (width m)) (a b : Nat) (o : Window.Oracle m) :=
  ∀ t w u, (Visible m (select p t w) (select p t u) → Reading p a b t u (o t w u)) ∧
    (¬Visible m (select p t w) (select p t u) → o t w u=0)

def scaleUp (b : Nat) (f : Profile m) : Profile m := fun u => b*f u

def scaleDown (K b : Nat) (w : Point m) (f : Profile m) : Profile m :=
  fun u => if distance w u ≤ size m then restore K b (f u) u else 0

theorem raise_ok (h : Landscape p) (a b : Nat) :
    Fits p a b (fun t w => scaleUp b (profile p.base t w)) := by
  intro t w u
  rw [visible_iff h]
  simp only [scaleUp,profile]
  constructor
  · intro inside
    rw [if_pos inside,readings h]
    exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  intro outside
  rw [if_neg outside,Nat.mul_zero]

theorem lower_ok (h : Landscape p) (clear : a < b) {o : Window.Oracle m}
    (ok : Fits p a b o) (t : Bits m) (w : Point m) :
    scaleDown p.base b w (o t w) = profile p.base t w := by
  funext u
  unfold scaleDown profile
  split
  · next inside => exact recover h clear ((ok _ _ _).1 ((visible_iff h _ _ _).mpr inside))
  rfl

def translate (f : Point m → Profile m → Profile m) : {k : Nat} → Plan m k → Plan m k
  | _,.done w => .done w
  | _,.ask w next => .ask w (fun z => translate f (next (f w z)))

theorem run (f : Point m → Profile m → Profile m) (o : Point m → Profile m)
    (d : Plan m k) :
    (translate f d).run o = d.run (fun w => f w (o w)) := by
  induction d with
  | done => rfl
  | ask w next ih => rw [translate,Plan.run,Plan.run]; exact ih _

def result (K : Nat) (o : Window.Oracle m) (t : Bits m) (d : Plan m k) :=
  decide (answer K t (d.run (o t)) = K)

theorem judge (h : Landscape p) (o : Window.Oracle m) (t : Bits m) (d : Plan m k) :
    result p.base o t d = true ↔ Within p.rule (select p t (d.run (o t))) p.base := by
  rw [result,decide_eq_true_eq,(h.exact _ _).threshold,answer]
  omega

theorem exact_up (K b : Nat) (t : Bits m) (d : Plan m k) :
    result K (fun t w => scaleUp b (profile K t w)) t d =
      (translate (fun _ => scaleUp b) d).wins K t := by
  rw [result,Plan.wins,run]

theorem exact_down (h : Landscape p) (clear : a<b) {o : Window.Oracle m} (ok : Fits p a b o)
    (t : Bits m) (d : Plan m k) :
    result p.base o t (translate (scaleDown p.base b) d) = d.wins p.base t := by
  rw [result,Plan.wins,run]
  simp only [lower_ok h clear ok]

#print axioms raise_ok
#print axioms lower_ok
#print axioms judge
#print axioms exact_up
#print axioms exact_down

theorem robust_lower (pos : 0<m) (h : Landscape p) (a b : Nat) (d : Plan m k)
    (ok : ∀ o, Fits p a b o → ∀ t, result p.base o t d = true) : 2^m ≤ k+1 := by
  apply Plan.lower pos p.base (translate (fun _ => scaleUp b) d)
  intro t
  exact (exact_up p.base b t d).symm.trans (ok _ (raise_ok h a b) _)

theorem robust_optimal (pos : 0<m) (h : Landscape p) (clear : a<b) :
    ∃ d : Plan m (2^m-1), ∀ o, Fits p a b o → ∀ t, result p.base o t d = true := by
  obtain ⟨d,best⟩ := Plan.sharp pos p.base
  exact ⟨translate (scaleDown p.base b) d,
    fun _ ok t => (exact_down h clear ok t d).trans (best t)⟩

def total (K : Nat) (o : Window.Oracle m) (t : Bits m) (ds : List (Plan m k)) :=
  Valley.hits (result K o t) ds

theorem robust_random (pos : 0<m) (h : Landscape p) (a b : Nat)
    (ds : List (Plan m k)) (live : 0<ds.length) (r s : Nat)
    (guarantee : ∀ o, Fits p a b o → ∀ t, r*ds.length ≤ s*total p.base o t ds) :
    r*2^m ≤ s*(k+1) := by
  apply Plan.randomized pos p.base (ds.map (translate (fun _ => scaleUp b)))
    (by rwa [List.length_map])
  intro t
  have ok := guarantee _ (raise_ok h a b) t
  rw [Plan.countWins,Valley.hits_map,List.length_map,←funext (exact_up p.base b t)]
  exact ok

theorem robust_sharp (pos : 0<m) (h : Landscape p) (clear : a<b) (k : Nat)
    (room : k+1 ≤ 2^m) : ∃ ds : List (Plan m k), ds.length = 2^m ∧
    ∀ o, Fits p a b o → ∀ t, k+1 ≤ total p.base o t ds := by
  obtain ⟨ds,size,yes⟩ := Plan.random_sharp pos k p.base room
  refine ⟨ds.map (translate (scaleDown p.base b)),by rw [List.length_map,size],?_⟩
  intro o ok t
  simp only [total,Valley.hits_map,exact_down h clear ok]
  exact yes t

#print axioms robust_lower
#print axioms robust_optimal
#print axioms robust_random
#print axioms robust_sharp

end Grid.Dense.Blur
