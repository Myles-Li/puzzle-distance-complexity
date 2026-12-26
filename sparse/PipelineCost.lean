-- 汇总直线、交点和补换，区间本身只收单位步费。
import sparse.Dual
import LocalTransport
namespace SharedLine

theorem total_mul (n k : Nat) (f : Nat → Nat) :
    total n (fun i => k*f i) = k * total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,total,ih,Nat.mul_add]

theorem total_change (n : Nat) {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  Nat.le_antisymm (total_mono n (fun i hi => Nat.le_of_eq (h i hi)))
    (total_mono n (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem total_shift (n : Nat) (f : Nat → Nat) :
    total (n+1) f = f 0 + total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih]
    rw [show total (n+1) (fun i => f (i+1)) = total n (fun i => f (i+1)) + f (n+1) from rfl]
    omega

theorem total_reverse (n : Nat) (f : Nat → Nat) :
    total n (fun i => f (n-1-i)) = total n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_shift]
    have a : total n (fun i => f (n+1-1-(i+1))) = total n f :=
      (total_change n (g := fun i => f (n-1-i)) (fun i _ => by
        dsimp; rw [show n+1-1-(i+1)=n-1-i from by omega])).trans ih
    rw [a]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, total, Nat.add_comm]

theorem interval_length (e s : Nat) :
    total e (fun i => if i < s then 0 else 1) = e-s := by
  induction e with
  | zero => simp [total]
  | succ e ih => rw [total,ih]; split <;> omega

end SharedLine
namespace SlideNet
open SlideCore SharedLine SharedLine.Spot

variable {n N L K S t i j q : Nat} {safe : Cell → Prop}
  {s d : Nat → Nat} {b : Map}

noncomputable def claimed (s d : Nat → Nat) (t i : Nat) :=
  match plan s d t i with
  | none => 0
  | some _ => 1

noncomputable def marks (s d : Nat → Nat) (t i q : Nat) : Nat :=
  if plan s d t i = some q then 1 else 0

theorem charge_once (s d : Nat → Nat) (ht : t < N) (e : Nat) :
    total e (claimed s d t) ≤ pulls s d N t := by
  have split : total e (claimed s d t) ≤ total e (fun i => total N (marks s d t i)) := by
    apply total_mono
    intro i _
    cases eq : plan s d t i with
    | none => simp [claimed,eq]
    | some q =>
      have qn : q < N := Nat.lt_trans (pull_legal eq).2.2.1 ht
      have id : marks s d t i = (fun j => if j=q then 1 else 0) := by
        funext j
        simp only [marks,eq,Option.some.injEq]
        by_cases he : q = j
        · subst q; rfl
        · simp [he,Ne.symm he]
      rw [id,one_cell,if_pos qn]
      simp [claimed,eq]
  rw [transpose e N (marks s d t)] at split
  refine Nat.le_trans split ?_
  apply total_mono
  intro q _
  by_cases used : plan s d t (d q) = some q
  · rw [if_pos used]
    apply one_sparse
    · intro i _; unfold marks; split <;> omega
    · intro i j _ _ pi pj
      unfold marks at pi pj
      split at pi
      · rename_i a
        split at pj
        · rename_i b
          exact (pull_legal a).2.2.2.symm.trans (pull_legal b).2.2.2
        · omega
      · omega
  rw [if_neg used]
  refine Nat.le_trans (m := total e (fun _ => 0)) ?_ (by rw [zero_total];omega)
  apply total_mono
  intro i _
  unfold marks
  split
  · rename_i a
    exact False.elim (used (by rw [(pull_legal a).2.2.2];exact a))
  · omega

def gapCross (w : Wire) (a i : Nat) : Nat :=
  if i < a then 0 else if dist (w (i+1)) (w i) = 1 then 0 else 1

def nCross (w : Wire) (a e : Nat) := total e (gapCross w a)

theorem price_point (K S : Nat) (s d : Nat → Nat) (b : Map) (t i : Nat) :
    (if i < s t then 0 else stepPrice K S (project b i) (project b (i+1)) (feed b s d t i))
      ≤ (if i < s t then 0 else 1) +
        (K*10) * gapCross (project b) (s t) i + (K*S) * claimed s d t i := by
  by_cases below : i < s t
  · rw [if_pos below]; exact Nat.zero_le _
  have nn := Nat.zero_le (K*S)
  simp only [stepPrice, gapCross, if_neg below]
  cases eq : plan s d t i with
  | none =>
    simp only [feed,project,swapSlots,eq,claimed,Nat.mul_zero,if_true]
    split <;> simp <;> omega
  | some q =>
    simp only [claimed,eq,Nat.mul_one]
    split <;> split <;> simp <;> omega

theorem price_single (K S : Nat) (s d : Nat → Nat) (b : Map) (ht : t < N) :
    bankPrice K S s d b t ≤ K*S + (d t-s t) +
      K*10*nCross (project b) (s t) (d t) + (K*S) * pulls s d N t := by
  have a := total_mono (d t)
    (f := fun i => if i < s t then 0 else stepPrice K S (project b i)
      (project b (i+1)) (feed b s d t i))
    (g := fun i => (if i < s t then 0 else 1) +
      (K*10)*gapCross (project b) (s t) i + (K*S)*claimed s d t i)
    (fun i _ => price_point K S s d b t i)
  rw [total_add,total_add,total_mul,total_mul,interval_length] at a
  have z := Nat.mul_le_mul_left (K*S) (charge_once s d ht (d t))
  change partialCost K S (project b) (feed b s d t) (s t) (d t) ≤ d t - s t +
    K*10*nCross (project b) (s t) (d t) + (K*S)*total (d t) (claimed s d t) at a
  unfold bankPrice
  omega

theorem price_all (K S U : Nat) (s d : Nat → Nat) (b : Map) (ordered : Ordered s d N)
    (cross : ∀ t, t < N → nCross (project b) (s t) (d t) ≤ U) :
    total N (bankPrice K S s d b) ≤ total N (fun t => d t - s t) +
      N * (2*(K*S) + K*10*U) := by
  have a := total_mono N (f:=bankPrice K S s d b)
    (g := fun t => K*S + (d t-s t) + K*10*U + (K*S)*pulls s d N t) (by
      intro t ht
      have one := price_single K S s d b ht
      have cap := Nat.mul_le_mul_left (K*10) (cross t ht)
      dsimp
      omega)
  rw [total_add,total_add,total_add,total_const,total_const,total_mul] at a
  have bound := Nat.mul_le_mul_left (K*S) (plan_budget ordered)
  rw [Nat.mul_comm (K*S) N] at bound
  rw [Nat.mul_add,Nat.mul_left_comm N 2]
  change N*(K*S) + total N (fun t => d t - s t) + N*(K*10*U) +
    K*S*total N (pulls s d N) ≥ total N (bankPrice K S s d b) at a
  omega


def straight (N : Nat) (sh dh sv dv : Nat → Nat) (t : Nat) :=
  (dv t - sv t) + 1 + (dh (N-1-t) - sh (N-1-t))

variable {H V U : Nat} {sh dh sv dv : Nat → Nat} {h v : Map}
    {blank : Nat → Cell} {goods : Nat → Cell} {A : Board}

theorem pipeline_cost (g : Dual n N H V S safe sh dh sv dv h v blank)
    (hc : ∀ t, t < N → nCross (project h) (sh t) (dh t) ≤ U)
    (vc : ∀ t, t < N → nCross (project v) (sv t) (dv t) ≤ U) (K : Nat) :
    total N (eventCost K S N sh dh sv dv h v) ≤ total N (straight N sh dh sv dv) +
      2*(N*(2*(K*S)+K*10*U)) := by
  have p := price_all K S U sh dh h (g.horiz.bounds.ord N (by omega)) hc
  have q := price_all K S U sv dv v (g.vert.bounds.ord N (by omega)) vc

  have a : total N (eventCost K S N sh dh sv dv h v) =
      total N (bankPrice K S sv dv v) + total N (fun _ => 1) + total N (bankPrice K S sh dh h) := by
    unfold eventCost
    rw [total_add,total_add,total_reverse N (bankPrice K S sh dh h)]
  have r : total N (straight N sh dh sv dv) = total N (fun t => dv t - sv t) +
      total N (fun _ => 1) + total N (fun t => dh t - sh t) := by
    unfold straight
    rw [total_add,total_add,total_reverse N (fun t => dh t - sh t)]
  rw [a,r]
  omega

-- 此处实际调用主目录真实局部移牌定理，不再以任意原语为假设。
theorem real_pipeline (g : Dual n N H V S safe sh dh sv dv h v blank)
    (hc : ∀ t, t < N → nCross (project h) (sh t) (dh t) ≤ U)
    (vc : ∀ t, t < N → nCross (project v) (sv t) (dv t) ≤ U)
    (s0 : inside n (blank 0))
    (start : ∀ j, j < N → A (h (pos sh dh N (slot j))) = goods (N-1-j)) :
    ∃ D, Run n A D (blank 0) (blank N) (total N (straight N sh dh sv dv) +
      2*(N*(2*(2992*S)+2992*10*U))) ∧
      ∀ j, j < N → D (v (pos sv dv N (slot j))) = goods j := by
  obtain ⟨D,r,hD⟩ := pipeline g local_transport.1 local_transport.2 s0 start
  exact ⟨D,r.weaken (pipeline_cost g hc vc 2992),hD⟩

#print axioms real_pipeline
end SlideNet
