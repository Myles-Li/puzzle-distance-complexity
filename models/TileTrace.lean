-- SPDX-License-Identifier: MIT
-- 基准赋值按标记表逐项填入。未标记位填假，保底输入填真。输出动作表不读原电路的可满足性。
import TileEmit
namespace TileNet.Frame.Site
open AIG DirectedTRVB Upper.Forge Physical SwitchCost
variable {I G : Type} [DecidableEq I] [DecidableEq G] {d : Circuit I G}
    {ii : Enum (Option I)} {gg : Enum (Option G)} {m : Nat}

def put : (m : Nat) → (Fin m → I) → Bits m → I → Bool
  | 0, _, _, _ => false
  | m+1, t, y, x =>
    if x=t 0 then y 0 else put m (fun i => t i.succ) (fun i => y i.succ) x

theorem put_at (t : Fin m → I) (one : Marked.Injective t) (y : Bits m) (j : Fin m) :
    put m t y (t j)=y j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [put]
    have diff : t i.succ ≠ t 0 := fun eq => Fin.succ_ne_zero i (one eq)
    rw [put,if_neg diff]
    exact ih _ (fun {_ _} eq => Fin.succ_inj.mp (one eq)) _ i

variable (b : AIG.Frame.Blueprint (Guard.circuit d) ii gg none)
    (pick : Fin m → I) (one : Marked.Injective pick) (seed : Bits m)

def beginBoard : Board (width b m) :=
  start b (obs pick) (obs_one one) seed (Nat.le_refl 1)

def trace (l : Layers d) : List (Pos (width b m)) :=
  route b (obs pick) (obs_one one) seed (Nat.le_refl 1)
    (Guard.layers l) (Guard.extend true (put m pick seed))

def paper :=
  letI := b.q.eq
  verified b (obs pick) (obs_one one) seed (Nat.le_refl 1)

theorem trace_ok (l : Layers d) :
    letI := b.q.eq
    let w := trace b pick one seed l
    let β := home b m
    let A := beginBoard b pick one seed
    Walk β A β w id β ∧ w.length=(paper b pick one seed).kit.plan.reference ∧
      BothEnds β w true ∧ sideStep false ∉ (β::w).map emb ∧ ProperGeodesics β A w := by
  letI := b.q.eq
  let h := paper b pick one seed
  let x := put m pick seed
  have eq : ∀ j, x (pick j)=seed j := put_at pick one seed
  obtain ⟨walk,len,ends,avoid⟩ := route_ok b (obs pick) (obs_one one) seed
    (Nat.le_refl 1) (Guard.layers l) _ (Guard.easy l x)
  have fee : h.price (Guard.extend true x)=h.kit.plan.reference := by
    have zero : distance seed (fun j => Guard.extend true x (obs pick j))=0 :=
      (zero_iff _ _).mpr eq
    rw [Printed.price,zero]
    change Grid.rawCost h.kit true 0=_
    have bias : h.kit.plan.bias=1 := rfl
    simp only [Grid.rawCost,RootPlan.reference,RootPlan.tip,bias,if_true]
    omega
  have exactFee := len.trans fee
  exact ⟨walk,exactFee,ends,avoid,BothEnds.reference_proper ends
    (h.placed.static (at_corner b m)) rfl exactFee⟩

theorem trace_bound (l : Layers d) :
    let n := width b m
    (trace b pick one seed l).length ≤ 2*(n*n) := by
  letI := b.q.eq
  let h := paper b pick one seed
  have fee := (trace_ok b pick one seed l).2.1
  have pos := side_pos (blue b).2.1
  exact Nat.le_trans (Nat.le_of_eq fee) (Nat.le_trans h.kit.plan.reference_ok
    (h.length_limit pos).2)

#print axioms put_at
#print axioms trace_ok
#print axioms trace_bound
end TileNet.Frame.Site
