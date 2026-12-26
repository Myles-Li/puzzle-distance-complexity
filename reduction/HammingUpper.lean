-- SPDX-License-Identifier: MIT
import HammingOracle

/-! 上界所用的有界见证、数值二分和逐前缀搜索。
    这里只要求外部给每张可达盘一个统一路径上限，未假设最短路已知。 -/
namespace PuzzleLogic

variable {P W A : Type} {r : Rules P W} {C : P → Prop} {p : P} {L k : Nat}

def Cap (r : Rules P W) (L : Nat) := ∀ p, Reach r p → Within r p L

theorem Within.limit (a : Cap r L) :
    Within r p k ↔ ∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w ≤ k := by
  constructor
  · rintro ⟨w,g,e⟩
    by_cases h : r.size w≤L
    · exact ⟨w,g,h,e⟩
    obtain ⟨v,b,x⟩ := a p ⟨w,g⟩
    exact ⟨v,b,x,by omega⟩
  rintro ⟨w,g,_,e⟩
  exact ⟨w,g,e⟩

theorem shorter_limit (a : Cap r L) :
    (∃ w, r.valid p w ∧ r.size w < k) ↔
    ∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w < k := by
  constructor
  · rintro ⟨w,g,e⟩
    by_cases h : r.size w≤L
    · exact ⟨w,g,h,e⟩
    obtain ⟨v,b,x⟩ := a p ⟨w,g⟩
    exact ⟨v,b,x,by omega⟩
  rintro ⟨w,g,_,e⟩
  exact ⟨w,g,e⟩

theorem exact_limited (a : Cap r L) :
    Exact r p k ↔
      (∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w ≤ k) ∧
      ¬∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w < k := by
  rw [Exact.dp,Within.limit a,shorter_limit a]

-- 可达性在外部可判定。即使不另给此判据，也能用一条有界可达证书触发全称分支。
theorem worst_formula (a : Cap r L) :
    WorstLE r C k ↔ ∀ p v, C p → r.valid p v → r.size v ≤ L →
      ∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w ≤ k := by
  constructor
  · exact fun h p v c good _ => (Within.limit a).mp (h p c ⟨_,good⟩)
  intro h p c reachable
  obtain ⟨v,good,b⟩ := a _ reachable
  exact (Within.limit a).mpr (h p v c good b)

theorem over_formula (a : Cap r L) :
    ¬WorstLE r C k ↔ ∃ p v, C p ∧ r.valid p v ∧ r.size v ≤ L ∧
      ∀ w, r.valid p w → r.size w ≤ L → k < r.size w := by
  rw [worst_formula a]
  simp

theorem count_yes_formula (a : Cap r L) :
    C p ∧ Reach r p ∧ Within r p k ↔
    C p ∧ ∃ w, r.valid p w ∧ r.size w ≤ L ∧ r.size w ≤ k := by
  rw [←Within.limit a]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by
    obtain ⟨w,g,_⟩ := h.2; exact ⟨_,g⟩,h.2⟩⟩

theorem count_no_formula (a : Cap r L) :
    C p ∧ Reach r p ∧ ¬ Within r p k ↔ C p ∧ Reach r p ∧
      ∀ w, r.valid p w → r.size w ≤ L → k < r.size w := by
  rw [Within.limit a]
  simp

theorem leastBounded {H : Nat → Prop} (n : Nat) (h : H n) :
    ∃ k, H k ∧ ∀ t, H t → k ≤ t := by
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    by_cases b : ∃ t, t<n ∧ H t
    · obtain ⟨t,lt,g⟩ := b
      exact ih t lt g
    exact ⟨n,h,fun t good => Nat.le_of_not_lt (fun lt => b ⟨t,lt,good⟩)⟩

theorem Reach.minimum (a : Cap r L) (h : Reach r p) :
    ∃ d, Exact r p d ∧ d ≤ L := by
  obtain ⟨d,u,lo⟩ := leastBounded (H:=Within r p) L (a _ h)
  exact ⟨d,⟨u,fun w v => lo _ ⟨w,v,Nat.le_refl _⟩⟩,lo _ (a _ h)⟩

theorem worst_exists (a : Cap r L) (C : P → Prop) : ∃ d, Worst r C d ∧ d ≤ L := by
  have hi : WorstLE r C L := fun p _ => a p
  obtain ⟨d,u,lo⟩ := leastBounded (H:=WorstLE r C) L hi
  exact ⟨d,⟨u,lo⟩,lo _ hi⟩

-- 二分 [lo,lo+2^depth) 中最小通过项，同时返回实际发出的询问串。
def bisectAux (oracle : Nat → Bool) : (depth lo : Nat) → Nat × List Nat
  | 0,lo => (lo,[])
  | d+1,lo =>
    let mid := lo+2^d-1
    let nxt := if oracle mid then lo else lo+2^d
    let pair := bisectAux oracle d nxt
    (pair.1,mid::pair.2)

theorem bisect_range (oracle : Nat → Bool) {value : Nat}
    (spec : ∀ j, oracle j=true ↔ value≤j) (depth lo : Nat)
    (h : lo ≤ value) (u : value < lo+2^depth) :
    (bisectAux oracle depth lo).1=value ∧
    (bisectAux oracle depth lo).2.length=depth ∧
    ∀ j, j ∈ (bisectAux oracle depth lo).2 → lo ≤ j ∧ j < lo+2^depth := by
  induction depth generalizing lo with
  | zero =>
    simp [bisectAux] at *
    omega
  | succ d ih =>
    let mid := lo+2^d-1
    let nxt := if oracle mid then lo else lo+2^d
    have positive : 0<2^d := Nat.pow_pos (by decide)
    have next : lo≤nxt ∧ nxt≤lo+2^d ∧ nxt≤value ∧ value<nxt+2^d := by
      rw [Nat.pow_succ] at u
      simp only [nxt]
      split
      · rename_i yes
        have left := (spec mid).mp yes
        simp only [mid] at left
        omega
      rename_i no
      have right : ¬value≤mid := fun h' => no ((spec mid).mpr h')
      simp only [mid] at right
      omega
    obtain ⟨eq,len,range⟩ := ih nxt next.2.2.1 next.2.2.2
    rw [bisectAux]
    refine ⟨eq,congrArg Nat.succ len,?_⟩
    intro j hj
    rw [Nat.pow_succ]
    rcases List.mem_cons.mp hj with here | later
    · omega
    have := range j later
    omega

def bisect (oracle : Nat → Bool) (bound : Nat) :=
  bisectAux oracle (bound.log2+1) 0

theorem bisect_spec (oracle : Nat → Bool) {d L : Nat} (cap : d≤L)
    (spec : ∀ k, oracle k=true ↔ d≤k) :
    (bisect oracle L).1=d ∧ (bisect oracle L).2.length=L.log2+1 ∧
    ∀ j, j ∈ (bisect oracle L).2 → j<2^(L.log2+1) := by
  obtain ⟨e,n,z⟩ := bisect_range oracle spec (L.log2+1) 0 (Nat.zero_le d)
    (by have := Nat.lt_log2_self (n:=L); omega)
  exact ⟨e,n,fun j h => by simpa using (z j h).2⟩

theorem readSingle (a : Cap r L) (h : Reach r p) (oracle : Nat → Bool)
    (spec : ∀ k, oracle k=true ↔ Within r p k) :
    Exact r p (bisect oracle L).1 ∧ (bisect oracle L).2.length=L.log2+1 := by
  obtain ⟨d,e,m⟩ := h.minimum a
  obtain ⟨z,n,_⟩ := bisect_spec oracle m (fun k => (spec k).trans e.threshold)
  exact ⟨by rw [z]; exact e,n⟩

theorem readWorst (a : Cap r L) (oracle : Nat → Bool)
    (spec : ∀ k, oracle k=true ↔ ¬WorstLE r C k) :
    Worst r C (bisect (fun k => !oracle k) L).1 ∧
      (bisect (fun k => !oracle k) L).2.length=L.log2+1 := by
  obtain ⟨d,e,m⟩ := worst_exists a C
  have matchAns (k : Nat) : (!oracle k)=true ↔ d≤k := by
    rw [← e.threshold]
    have := not_congr (spec k)
    simpa using this
  obtain ⟨z,n,_⟩ := bisect_spec (fun k => !oracle k) m matchAns
  exact ⟨by rw [z]; exact e,n⟩

-- 逐步读出一条最优解。在有界字母表上试所有可能的下一步。
def chooseNext (oracle : List A → Bool) (dummy : A) (prev : List A) :
    List A → A × Nat
  | [] => (dummy,0)
  | a::as => if oracle (prev++[a]) then (a,1) else
      let pair := chooseNext oracle dummy prev as
      (pair.1,pair.2+1)

theorem choiceBound (oracle : List A → Bool) (dummy : A) (prev letters : List A)
    (yes : ∃ a, a ∈ letters ∧ oracle (prev++[a])=true) :
    oracle (prev++[(chooseNext oracle dummy prev letters).1])=true ∧
    (chooseNext oracle dummy prev letters).2≤letters.length := by
  induction letters with
  | nil => obtain ⟨_,bad,_⟩ := yes; cases bad
  | cons a as ih =>
    rw [chooseNext]
    split
    · rename_i h; exact ⟨h,Nat.succ_le_succ (Nat.zero_le _)⟩
    rename_i no
    obtain ⟨b,m,e⟩ := yes
    have ne : b≠a := fun h => no (h ▸ e)
    have t := ih ⟨b,(List.mem_cons.mp m).resolve_left ne,e⟩
    exact ⟨t.1,Nat.succ_le_succ t.2⟩

def readPath (oracle : List A → Bool) (dummy : A) (letters : List A) :
    Nat → List A → List A × Nat
  | 0,prev => (prev,0)
  | k+1,prev =>
    let one := chooseNext oracle dummy prev letters
    let rest := readPath oracle dummy letters k (prev++[one.1])
    (rest.1,rest.2+one.2)

theorem pathBound (goal : List A → Prop) (oracle : List A → Bool) (dummy : A)
    (letters : List A) (all : ∀ a, a∈letters) (depth : Nat)
    (spec : ∀ prev, oracle prev=true ↔
      ∃ xs, goal (prev++xs) ∧ (prev++xs).length=depth)
    (k : Nat) (prev : List A) (size : prev.length+k=depth) (good : oracle prev=true) :
    goal (readPath oracle dummy letters k prev).1 ∧
    (readPath oracle dummy letters k prev).1.length=depth ∧
    (readPath oracle dummy letters k prev).2 ≤ k*letters.length := by
  induction k generalizing prev with
  | zero =>
    obtain ⟨xs,h,d⟩ := (spec prev).mp good
    rw [List.length_append] at d
    have empty : xs=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact ⟨by simpa [readPath] using h,by simpa [readPath] using size,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨xs,h,d⟩ := (spec prev).mp good
    cases xs with
    | nil => simp at d; omega
    | cons a rest =>
      have next : oracle (prev++[a])=true := by
        apply (spec _).mpr
        exact ⟨rest,by simpa using h,by simpa using d⟩
      obtain ⟨ok,b⟩ := choiceBound oracle dummy prev letters ⟨a,all _,next⟩
      obtain ⟨x,y,z⟩ := ih _ (by simp; omega) ok
      rw [readPath,Nat.succ_mul]
      exact ⟨x,y,Nat.add_le_add z b⟩

theorem optimalPath {r : Rules P (List A)} (size : ∀ w, r.size w=w.length)
    (goal : Exact r p k) (oracle : List A → Bool) (dummy : A)
    (letters : List A) (all : ∀ a, a∈letters)
    (spec : ∀ prev, oracle prev=true ↔
      ∃ xs, r.valid p (prev++xs) ∧ (prev++xs).length=k) :
    Optimal r p (readPath oracle dummy letters k []).1 ∧
    (readPath oracle dummy letters k []).2 ≤ k*letters.length := by
  obtain ⟨w,good,c⟩ := goal.value
  have yes : oracle []=true :=
    (spec _).mpr ⟨w,good,by simpa [size] using c⟩
  obtain ⟨x,y,z⟩ := pathBound (r.valid p) oracle dummy letters all k spec k [] (by simp) yes
  exact ⟨(goal.optimal x).mpr ((size _).trans y),z⟩

#print axioms exact_limited
#print axioms worst_formula
#print axioms over_formula
#print axioms readSingle
#print axioms readWorst
#print axioms optimalPath
end PuzzleLogic
