-- SPDX-License-Identifier: MIT
import RootResult
/-!
从真实轨迹的管外格计算连通分量。一次迭代至多加入一个新格，
即使原路径反复访问同一位置，也只需线性轮数。保留扫描格数供复杂度核对。
-/
namespace Grid.Scan
open TileCharge Physical
variable {x y : Cell} {u v : Nat} {s t : List Cell} {tube : Pipe}

def neighbors (x : Cell) : List Cell :=
  [(x.1,x.2+1),(x.1,x.2-1),(x.1+1,x.2),(x.1-1,x.2)]

theorem neighbor_iff : y ∈ neighbors x ↔ Adj x y := by
  obtain ⟨a,b⟩ := y
  simp [neighbors,Adj]
  omega

def Hit (tube : Pipe) (u : Nat) (x : Cell) := ∃ y, Adj x y ∧ tube y=some u
def hit (tube : Pipe) (u : Nat) (x : Cell) :=
  (neighbors x).any fun y => decide (tube y=some u)

theorem hit_iff : hit tube u x=true ↔ Hit tube u x := by
  simp [hit,List.any_eq_true,neighbor_iff,Hit]

def origin (tube : Pipe) (u : Nat) : List Cell → List Cell
  | [] => []
  | x::s =>
    let t := origin tube u s
    if hit tube u x && !(decide (x∈t)) then x::t else t

theorem origin_iff : x∈origin tube u s ↔ x∈s ∧ Hit tube u x := by
  induction s with
  | nil => simp [origin]
  | cons y s ih =>
    simp only [origin]
    by_cases e : x=y
    · subst y
      by_cases h : hit tube u x=true
      · have good := hit_iff.mp h
        by_cases q : x∈s <;> simp [h,good,ih,q]
      have bad := mt hit_iff.mpr h
      simp [h,bad,ih]
    split <;> simp [e,ih]

theorem origin_unique : Unique (origin tube u s) := by
  induction s with
  | nil => trivial
  | cons y s ih =>
    simp only [origin]
    split
    · rename_i h
      simp at h
      exact ⟨h.2,ih⟩
    exact ih

def frontier (t : List Cell) (y : Cell) :=
  !(decide (y∈t)) && t.any fun x => decide (y∈neighbors x)

theorem frontier_iff :
    frontier t y=true ↔ y∉t ∧ ∃ x, x∈t ∧ Adj x y := by
  simp [frontier,List.any_eq_true,neighbor_iff]

def find (t : List Cell) : List Cell → Option Cell × Nat
  | [] => (none,0)
  | y::s =>
    if frontier t y then (some y,1)
    else let r := find t s
         (r.1,r.2+1)

theorem find_cost : (find t s).2 ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons y s ih =>
    simp only [find,List.length_cons]
    split <;> simp only <;> omega

theorem find_some (e : (find t s).1=some y) :
    y∈s ∧ y∉t ∧ ∃ x, x∈t ∧ Adj x y := by
  induction s with
  | nil => contradiction
  | cons x s ih =>
    simp only [find] at e
    split at e
    · rename_i h
      have := Option.some.inj e
      subst x
      exact ⟨by simp,frontier_iff.mp h⟩
    exact ⟨List.mem_cons.mpr (.inr (ih e).1),(ih e).2⟩

theorem find_none (e : (find t s).1=none) (hx : x∈t) (hy : y∈s) (adj : Adj x y) :
    y∈t := by
  induction s with
  | nil => contradiction
  | cons z s ih =>
    simp only [find] at e
    split at e
    · contradiction
    rename_i no
    rcases List.mem_cons.mp hy with rfl|old
    · exact Classical.byContradiction fun h => no (frontier_iff.mpr ⟨h,x,hx,adj⟩)
    exact ih e old


def fill (s : List Cell) : Nat → List Cell → List Cell × Nat
  | 0,t => (t,0)
  | k+1,t =>
    let a := find t s
    match a.1 with
    | none => (t,a.2)
    | some y =>
      let r := fill s k (y::t)
      (r.1,a.2+r.2)

theorem fill_cost (s t : List Cell) (k : Nat) : (fill s k t).2 ≤ k*s.length := by
  induction k generalizing t with
  | zero => simp [fill]
  | succ k ih =>
    have a := find_cost (s:=s) (t:=t)
    simp only [fill,Nat.succ_mul]
    split
    · exact Nat.le_trans a (Nat.le_add_left _ _)
    · rename_i y _
      have := ih (y::t)
      simp only
      omega

theorem fill_correct (k : Nat) (large : s.length < k+t.length)
    (unique : Unique t) (sub : ∀ x, x∈t → x∈s) :
    let r := (fill s k t).1
    (∀ x, x∈t → x∈r) ∧ ClosedOn s (fun x => x∈r) ∧
    ∀ P, (∀ x, x∈t → P x) → ClosedOn s P → ∀ x, x∈r → P x := by
  induction k generalizing t with
  | zero =>
    have := TileCharge.subset_length t s unique sub
    omega
  | succ k ih =>
    simp only [fill]
    split
    · rename_i h
      exact ⟨fun _ e => e,fun _ _ h₁ _ h₂ h₃ => find_none h h₁ h₂ h₃,
        fun _ known _ => known⟩
    · rename_i y some
      obtain ⟨hy,ny,x,hx,e⟩ := find_some some
      have lt : s.length < k+(y::t).length := by simp only [List.length_cons]; omega
      have sub' (z) (h : z∈y::t) : z∈s := by
        rcases List.mem_cons.mp h with rfl|p
        · exact hy
        exact sub z p
      obtain ⟨cover,closed,minimal⟩ := ih lt ⟨ny,unique⟩ sub'
      refine ⟨fun _ z => cover _ (List.mem_cons.mpr (.inr z)),closed,?_⟩
      intro P known close
      apply minimal _ _ close
      intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · exact close x (sub x hx) (known x hx) _ hy e
      exact known _ old


def cleared (tube : Pipe) (vis : List Cell) :=
  vis.filter fun x => decide (tube x=none)

def collect (tube : Pipe) (vis : List Cell) (u : Nat) :=
  let s := cleared tube vis
  fill s (s.length+1) (origin tube u s)

def paired (tube : Pipe) (vis : List Cell) (u v : Nat) :=
  (collect tube vis u).1.any (hit tube v)

theorem collect_cost (tube : Pipe) (vis : List Cell) (u : Nat) :
    (collect tube vis u).2 ≤ (vis.length+1)*vis.length := by
  have le : (cleared tube vis).length ≤ vis.length := by
    induction vis with
    | nil => simp [cleared]
    | cons x xs ih =>
      simp only [cleared,List.filter_cons,List.length_cons] at *
      split <;> simp [List.length_cons] <;> omega
  exact Nat.le_trans (fill_cost _ _ _) (Nat.mul_le_mul (Nat.add_le_add_right le 1) le)

variable {d : RootPlan} {vis : List Cell}

theorem collect_closed (foot : Footprint d vis s) (u : Nat) :
    let r := (collect d.tube vis u).1
    (∀ x, x∈s → Hit d.tube u x → x∈r) ∧ ClosedOn s (fun x => x∈r) ∧
    ∀ P, (∀ x, x∈s → Hit d.tube u x → P x) → ClosedOn s P → ∀ x, x∈r → P x := by
  let a := cleared d.tube vis
  have eq (x : Cell) : x∈a ↔ x∈s := by simp [a,cleared,List.mem_filter,foot.spec]
  have le : a.length < a.length+1+(origin d.tube u a).length := by omega
  obtain ⟨init,close,done⟩ := fill_correct _ le origin_unique
    (fun _ h => (origin_iff.mp h).1)
  refine ⟨fun x hx hit => init x (origin_iff.mpr ⟨(eq x).mpr hx,hit⟩),?_,?_⟩
  · exact fun x hx h y hy e => close x ((eq x).mpr hx) h y ((eq y).mpr hy) e
  intro P old step
  refine done P (fun x h => old x ((eq x).mp (origin_iff.mp h).1) (origin_iff.mp h).2) ?_
  exact fun x hx h y hy e => step x ((eq x).mp hx) h y ((eq y).mp hy) e

#print axioms collect_cost
#print axioms collect_closed


end Grid.Scan
