-- SPDX-License-Identifier: MIT
import CapWalk

/-!
五阶实盘上的最短路与每条真子路最优的另一条路。
全部证明在 Lean 内核中归约或演绎，不调用外部搜索器。
坐标从零起，第一项为行，第二项为列，按目标格命名标签。
-/
namespace Five
open TileCharge Physical

abbrev V := Pos 5
abbrev G := Board 5
def corner : V := (4,4)
def west : V := (4,3)
def north : V := (3,4)
def region : List Cell := [(1,3),(1,4),(2,2),(2,3),(3,2)]
def src (p : V) : V :=
  if p = (1,3) then (1,4)
  else if p = (1,4) then (3,2)
  else if p = (2,2) then (2,3)
  else if p = (2,3) then (1,3)
  else if p = (3,2) then (2,2)
  else p

def short : List V :=
  [(3,4),(2,4),(1,4),(1,3),(2,3),(2,4),(3,4),(3,3),(2,3),(2,2),(3,2),(3,3),(3,4),(4,4)]
def long : List V :=
  [(4,3),(3,3),(3,4),(2,4),(1,4),(1,3),(2,3),(2,4),(3,4),(3,3),(2,3),(2,2),(3,2),(3,3),(4,3),(4,4)]

-- 实盘合法性检查器。
def run (A : G) (p : V) : List V → G × V
  | [] => (A,p)
  | q::us => run (trade A p q) q us

def steps (p : V) : List V → Bool
  | [] => true
  | q::us => decide (MD (emb p) (emb q) = 1) && steps q us

theorem checked {A : G} {p : V} {us : List V} (hole : A p = corner)
    (ok : steps p us = true) : Walk corner A p us (run A p us).1 (run A p us).2 := by
  induction us generalizing A p with
  | nil => exact .stop hole
  | cons q us ih =>
    simp [steps] at ok
    have hne : Adj (emb p) (emb q) := by
      have eq := ok.1
      unfold Adj
      unfold MD at eq
      omega
    exact .step hole hne (ih (by simp [trade,apart hne,hole]) ok.2)

set_option maxHeartbeats 2000000
theorem done (us : List V) (ok : steps corner us = true)
    (eq : ∀ i j : Fin 5, (run src corner us).1 (i,j) = (i,j))
    (last : (run src corner us).2 = corner) :
    Walk corner src corner us id corner := by
  have h := checked (A:=src) (p:=corner) rfl ok
  have e : (run src corner us).1 = id := by
    funext x
    exact eq x.1 x.2
  rwa [e,last] at h

theorem short_ok : Walk corner src corner short id corner :=
  done short (by decide) (by decide) rfl

theorem long_ok : Walk corner src corner long id corner :=
  done long (by decide) (by decide) rfl

-- 空格到某个错格的去路和回路总共需要碰到至少两个不同邻格。
def guardAt (t n p : V) : V := if p = t then n else t

theorem trapped {A B : G} {p q : V} {us : List V} (h : Walk corner A p us B q)
    (t n : V) (lock : ∀ z, z ∈ p::us → Adj (emb t) (emb z) → z = n) :
    A (guardAt t n p) = B (guardAt t n q) := by
  induction h with
  | stop => rfl
  | @step A B p q r us _ e _ ih =>
    rw [← ih (fun z m => lock z (List.mem_cons.mpr (.inr m)))]
    have nqp := apart e
    by_cases a : p = t
    · subst p
      have eq := lock q (by simp) e
      subst n
      simp [guardAt,trade,nqp,Ne.symm nqp]
    by_cases b : q = t
    · subst q
      have eq := lock p (by simp) (other_way e)
      subst n
      simp [guardAt,trade,a]
    simp [guardAt,trade,a,b,Ne.symm a,Ne.symm b]

theorem beside {us : List V} (h : Walk corner src corner us id corner)
    (t n : V) (bad : src t ≠ t) (nt : corner ≠ t) :
    ∃ z, z ∈ corner::us ∧ Adj (emb t) (emb z) ∧ z ≠ n := by
  apply Classical.byContradiction
  intro no
  have e := trapped h t n (by
    intro z m a
    exact Classical.byContradiction (fun neq => no ⟨z,m,a,neq⟩))
  exact bad (by simpa [guardAt,nt] using e)

def top : List V := [(0,4),(2,4)]
def low : List V := [(3,1),(3,3),(4,2)]

instance instAdj (p q : Cell) : Decidable (Adj p q) := by unfold Adj; infer_instance

theorem forced {us : List V} (h : Walk corner src corner us id corner) :
    (∃ a, a ∈ top ∧ a ∈ corner::us) ∧
    (∃ b, b ∈ low ∧ b ∈ corner::us) ∧ (north ∈ corner::us ∨ west ∈ corner::us) := by
  obtain ⟨a,ma,ha,na⟩ := beside h (1,4) (1,3) (by decide) (by decide)
  obtain ⟨b,mb,hb,nb⟩ := beside h (3,2) (2,2) (by decide) (by decide)
  have pa : ∀ i j : Fin 5, Adj (emb ((1,4):V)) (emb (i,j)) → ((i,j):V) ≠ (1,3) →
      ((i,j):V) ∈ top := by decide
  have pb : ∀ i j : Fin 5, Adj (emb ((3,2):V)) (emb (i,j)) → ((i,j):V) ≠ (2,2) →
      ((i,j):V) ∈ low := by decide
  refine ⟨⟨a,pa _ _ ha na,ma⟩,⟨b,pb _ _ hb nb,mb⟩,?_⟩
  cases us with
  | nil =>
    have ac : a = corner := by simpa using ma
    subst a
    have ne : ¬ Adj (emb ((1,4):V)) (emb corner) := by decide
    exact False.elim (ne ha)
  | cons x xs =>
    cases h with
    | step _ e _ =>
      have pc : ∀ i j : Fin 5, Adj (emb corner) (emb (i,j)) →
        ((i,j):V) = north ∨ ((i,j):V) = west := by decide
      have ex : x = north ∨ x = west := pc _ _ e
      rcases ex with he | he <;> simp [he]

def β : Cell := (4,4)

structure Initial (a : Arr) : Prop where
  l9 : a (1,3) = (2,3)
  l10 : a (1,4) = (1,3)
  l13 : a (2,2) = (3,2)
  l14 : a (2,3) = (2,2)
  l18 : a (3,2) = (1,4)

theorem initial {a : Arr} (ha : Mirrors src a) : Initial a :=
  ⟨ha (2,3),ha (1,3),ha (3,2),ha (2,2),ha (1,4)⟩

def Final (c : Arr) := ∀ t, t ∈ region → c t = t

theorem finalEq {c : Arr} (hc : Mirrors (id : G) c) : Final c := by
  intro t m
  simp only [region,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact hc (1,3)
  · exact hc (1,4)
  · exact hc (2,2)
  · exact hc (2,3)
  · exact hc (3,2)

theorem init_cost {a c : Arr} (ha : Initial a) (hc : Final c) : need a c region = 8 := by
  simp only [region,need,ha.l9,ha.l10,ha.l13,ha.l14,ha.l18,
    hc (1,3) (by decide),hc (1,4) (by decide),hc (2,2) (by decide),
    hc (2,3) (by decide),hc (3,2) (by decide)]
  decide

theorem disjoint {a : Arr} (ha : Initial a) (inj : Inj a) {t : Cell}
    (out : t ∉ region) : a t ∉ region := by
  intro m
  simp only [region,List.mem_cons,List.not_mem_nil,or_false] at m
  apply out
  rcases m with eq|eq|eq|eq|eq
  · rw [inj _ _ (eq.trans ha.l10.symm)]; decide
  · rw [inj _ _ (eq.trans ha.l18.symm)]; decide
  · rw [inj _ _ (eq.trans ha.l14.symm)]; decide
  · rw [inj _ _ (eq.trans ha.l9.symm)]; decide
  · rw [inj _ _ (eq.trans ha.l13.symm)]; decide

theorem worse {a : Arr} (ha : Initial a) {z t : Cell} (mem : t ∈ region)
    (out : z ∉ region) (nn : z ≠ (2,4)) (ne : Adj z (a t)) :
    MD (a t) t + 1 ≤ MD z t := by
  rcases z with ⟨r,c⟩
  simp only [region,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;>
    simp [region,ha.l9,ha.l10,ha.l13,ha.l14,ha.l18,MD,Adj] at out nn ne ⊢ <;> omega

theorem extra {a c : Arr} {xs : List Cell} (h : Run β a xs c)
    (ha : Initial a) (hc : Final c) (inj : Inj a) (nn : a β ≠ (2,4))
    (avoid : ∀ z, z ∈ visits β a xs → z ≠ (3,4) ∧ z.2 < 5) :
    ∃ t, t ∈ region ∧ MD (a t) (c t) + 2 ≤ moves t xs := by
  induction h with
  | nil a =>
    have e := ha.l9
    rw [hc (1,3) (by decide)] at e
    contradiction
  | @cons a c t xs nt e tail ih =>
    have out := disjoint ha inj (t:=β) (by decide)
    by_cases mem : t ∈ region
    · refine ⟨t,mem,?_⟩
      have more := worse ha mem out nn e
      have rest := tail.cost t nt
      simp [slide,nt,hc t mem,moves] at rest ⊢
      omega

    · have fixed : ∀ v, v ∈ region → slide β t a v = a v := by
        intro v mv
        have nb : v ≠ β := by intro eq; subst v; exact (show β ∉ region by decide) mv
        exact if_neg nb |>.trans (if_neg (show v ≠ t from fun eq => mem (eq ▸ mv)))
      have hs : Initial (slide β t a) := by
        constructor <;> rw [fixed _ (by decide)]
        · exact ha.l9
        · exact ha.l10
        · exact ha.l13
        · exact ha.l14
        · exact ha.l18
      have nz : slide β t a β ≠ (2,4) := by
        have side := avoid (a β) (by simp [visits])
        simp [slide]
        intro eq
        rw [eq] at e
        generalize a β = p at e out side
        rcases p with ⟨r,c⟩
        simp [region,Adj] at e out side
        omega
      obtain ⟨v,mv,hv⟩ := ih hs hc (slide_inj inj nt) nz (by
        intro z m
        exact avoid z (by simp [visits,m]))
      rw [fixed v mv] at hv
      exact ⟨v,mv,by simp only [moves]; omega⟩

theorem inj_last {a c : Arr} {xs : List Cell} (h : Run β a xs c) (ha : Inj a) : Inj c := by
  induction h with
  | nil => exact ha
  | cons nt _ _ ih => exact ih (slide_inj ha nt)

end Five

