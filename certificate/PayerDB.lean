-- SPDX-License-Identifier: MIT
-- 单个模式允许任意逐轴费率。若未跟踪牌免费的前提成立，最优费用精确等于受权曼哈顿和。
import PayerWallet
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {A : Type} [DecidableEq A] {n k b scale : Nat}
  {u z t : Normal n} {l : Number n} {g : Group (Number n)}

theorem cost_supported (f : A → Nat) (v w : List A)
    (h : ∀ a,f a≠0 → count a v≤count a w) : cost f v≤cost f w := by
  induction v generalizing w with
  | nil => exact Nat.zero_le _
  | cons a v ih =>
    rw [cost_cons]
    by_cases free : f a=0
    · rw [free,Nat.zero_add]
      apply ih
      intro x paid
      have t := h x paid
      rw [count] at t
      omega
    have many := h a free
    rw [count,if_pos rfl] at many
    obtain ⟨w',e,sub⟩ := pay_one f a w (by omega)
    rw [e]
    apply Nat.add_le_add_left
    apply ih
    intro x paid
    have t := h x paid
    rw [count,sub] at t
    omega

def Unpaid (g : Group A) := ∀ d,g.price (none,d)=0

def offered (n : Nat) (u : Normal n) (g : Group (Number n)) :=
  cost g.price ((wallet n u (rowGoal n)).map (forget g.labels))

noncomputable def db (n : Nat) (u : Normal n) (g : Group (Number n)) :=
  projected project (rule n) u (rowGoal n) g

theorem one_path (slip : Slip n u l) (g : Group (Number n)) :
    ∃ d, db n u g≤offered n u g+2*charge g (l,d) := by
  obtain ⟨w,d,_,run,pay⟩ := trace slip
  have eq := cost_eq (forgotten pay (forget g.labels)) g.price
  have low : db n u g≤cost g.price (w.map (forget g.labels)) := minimum_le ⟨_,run g.labels,rfl⟩
  refine ⟨d,Nat.le_trans low ?_⟩
  rw [eq,List.map_cons,List.map_cons,cost_cons,cost_cons]
  unfold offered charge
  omega

theorem unlisted (P : List A) (a : A) (out : a∉P) (d : Bool) (w : List (Full A)) :
    count (some a,d) (w.map (forget P))=0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,count,ih]
    have neq : (some a,d)≠forget P b := by
      intro eq
      have left := congrArg Prod.fst eq
      simp only [forget] at left
      split at left
      · next m => exact out ((Option.some.inj left).symm ▸ m)
      contradiction
    simp [neq]

theorem db_lower (free : Unpaid g) {w : List (Tag (Number n))}
    (run : Charged (rule n g.labels) (project g.labels u) w (project g.labels (rowGoal n))) :
    offered n u g≤cost g.price w := by
  apply cost_supported
  rintro ⟨a,d⟩ paid
  cases a with
  | none => exact False.elim (paid (free d))
  | some i =>
    by_cases inside : i∈g.labels
    · let j : Sub g.labels := ⟨i,inside⟩
      change count (watched j d) _ ≤ count (watched j d) _
      rw [forget_tracked,wallet_entry]
      have bound := (counted run j d).1
      cases d <;> exact bound
    rw [unlisted _ _ inside]
    exact Nat.zero_le _

theorem db_exact (slip : Slip n u l) (free : Unpaid g) (miss : l∉g.labels) :
    db n u g=offered n u g := by
  obtain ⟨d,le⟩ := one_path slip g
  have no : charge g (l,d)=0 := by simpa [charge,forget,miss] using free d
  apply Nat.le_antisymm
  · simpa [no] using le
  obtain ⟨v,run,_⟩ := exact_axes slip g.labels miss
  let f := fun m => ∃ w,Charged (rule n g.labels) (project g.labels u) w
    (project g.labels (rowGoal n)) ∧ cost g.price w=m
  obtain ⟨w,paid,eq⟩ := (minimum_spec (P:=f) ⟨_,v,run,rfl⟩).1
  exact Nat.le_trans (db_lower free paid) (Nat.le_of_eq eq)

theorem mapped_fresh {B : Type} {f : A → B} (inj : ∀ i j, f i=f j → i=j)
    {w : List A} (d : Distinct w) : Distinct (w.map f) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_,ih d.2⟩
    intro h
    obtain ⟨j,m,eq⟩ := List.mem_map.mp h
    exact d.1 (inj _ _ eq ▸ m)

theorem omitted {id : Fin k → A} (inj : ∀ i j,id i=id j → i=j)
    {P : List A} (small : P.length<k) : ∃ i,id i∉P := by
  apply Classical.byContradiction
  intro bad
  have high : ((Belt.indices k).map id).length≤P.length := by
    apply length_le (mapped_fresh inj (Belt.index_fresh k))
    intro x mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact Classical.byContradiction (fun off => bad ⟨i,off⟩)
  rw [List.length_map,Belt.index_size] at high
  omega

def Many (n k : Nat) (u : Normal n) :=
  ∃ id : Fin k → Number n, (∀ i j,id i=id j → i=j) ∧ ∀ i, Slip n u (id i)

theorem Many.exact (m : Many n k u) (small : g.labels.length<k) (free : Unpaid g) :
    db n u g=offered n u g := by
  obtain ⟨id,inj,p⟩ := m
  obtain ⟨i,miss⟩ := omitted inj small
  exact db_exact (p i) free miss

theorem Many.allocated (m : Many n k u) (small : b<k)
    (groups : List (Group (Number n))) (ok : Allocated groups b scale)
    (free : ∀ g∈groups, Unpaid g) :
    total (groups.map (db n u))≤scale*score n u := by
  have pass := total_eq_on (l:=groups) (f:=db n u) (g:=offered n u)
    (fun g mem => m.exact (Nat.lt_of_le_of_lt (ok.1 g mem).1 small) (free g mem))
  rw [pass]
  have due := allocations groups (wallet n u (rowGoal n)) scale ok.2
  rw [wallet_size] at due
  exact due

#print axioms cost_supported
#print axioms one_path
#print axioms db_lower
#print axioms db_exact
#print axioms omitted
#print axioms Many.exact
#print axioms Many.allocated

-- MARKER
end Geo.Axis
