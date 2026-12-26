/-
SPDX-License-Identifier: MIT
在目标第一次生成前，队列中没有目标。给所有非目标键值同减一，
保留每一对键值的比较结果及平局关系，包括任意次重开后的队列。
-/
import GeoEarly
set_option maxHeartbeats 1100000
namespace OptimalSearch.AStar.Early
open Tie
variable {X : Type} {E : X → X → Prop} {next : X → List X}
  {H G : X → Nat} {s t x : X} {u : Node X} {st : State X}
  {L n D d k : Nat} {mode : Option Bool} {deep : Bool}

def Shift (E : X → X → Prop) (s t : X) (H G : X → Nat) :=
  ∀ x k, Walk E s k x → x≠t → H x+1=G x

variable [DecidableEq X]

theorem BeforeHit.shift_pick (p : BeforeHit next H L s t mode n st)
    (enum : Enumerates E next) (sl : Shift E s t H G)
    (b : Picked mode H L st.queue u) : Picked mode G L st.queue u := by
  have one (v : Node X) (hv : v∈st.queue) : score H L v+1=score G L v := by
    have key := sl v.x v.g ((run_inv enum p.prefix).queueOk.1 v hv) (p.absent _ hv)
    unfold score
    omega
  have a := one _ b.minimal.1
  cases mode with
  | none =>
    refine ⟨b.minimal.1,?_⟩
    intro v hv
    have := one v hv
    have := b.minimal.2 v hv
    omega
  | some deep =>
    have best : Best H L deep st.queue u := b
    refine ⟨best.1,?_⟩
    intro v hv
    have := one v hv
    have cmp := best.2 v hv
    rcases cmp with lt|⟨eq,pref⟩
    · exact Or.inl (by omega)
    exact Or.inr ⟨by omega,pref⟩

theorem BeforeHit.shift (p : BeforeHit next H L s t mode n st)
    (enum : Enumerates E next) (sl : Shift E s t H G) :
    BeforeHit next G L s t mode n st := by
  induction p with
  | start ne => exact .start ne
  | step p b clean ih => exact .step ih (p.shift_pick enum sl b) clean

theorem Found.shift (a : Found next H L s t mode n st u)
    (enum : Enumerates E next) (sl : Shift E s t H G) :
    Found next G L s t mode n st u :=
  ⟨a.path.shift enum sl,a.path.shift_pick enum sl a.chosen,a.hit⟩

theorem tight_shift (ret : Returns E s t) (pos : 0<L) :
    Shift E s t (Geo.tight E t L) (exactH E t L) := by
  intro v k path ne
  obtain ⟨d,r⟩ := ret v k path
  have dist := Relative.distance_exact r
  have long : 0<Relative.distance E t v := by
    have p := dist.1
    generalize Relative.distance E t v=m at p ⊢
    cases p with
    | root => exact False.elim (ne rfl)
    | snoc => omega
  exact Geo.tight_error pos dist long

-- 前驱估价恰好为一时，首次生成目标给出最短路。
def Last (E : X → X → Prop) (t : X) (G : X → Nat) (L : Nat) :=
  ∀ x, x≠t → E x t → G x=L

theorem exact_last (E : X → X → Prop) (t : X) (L : Nat) : Last E t (exactH E t L) L := by
  intro x ne e
  have opt : Exact E x t 1 := by
    refine ⟨.snoc .root e,?_⟩
    intro k p
    cases p with
    | root => exact False.elim (ne rfl)
    | snoc => omega
  simp only [exactH,Geo.distance_value opt,Nat.mul_one]

theorem Found.above (a : Found next H L s t mode n st u) (enum : Enumerates E next)
    (opt : Exact E s t D) (last : Last E t H L) : Above H L D st.queue := by
  intro v hv
  have low := Nat.mul_le_mul_left L (opt.2 _ (a.walk enum))
  have bound := a.chosen.minimal.2 v hv
  rw [score,last _ a.not_goal (a.edge enum),←Nat.mul_succ] at bound
  exact Nat.le_trans low bound

theorem Found.shortest (a : Found next H L s t mode n st u) (enum : Enumerates E next)
    (adm : Admissible E H L t) (pos : 0<L) (opt : Exact E s t D)
    (last : Last E t H L) : u.g+1=D := by
  have bound := score_bound (a.inv enum) adm opt.1 a.chosen.minimal
  rw [score,last _ a.not_goal (a.edge enum),←Nat.mul_succ] at bound
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_left bound pos) (opt.2 _ (a.walk enum))


theorem Found.tight_optimal (a : Found next (Geo.tight E t L) L s t mode n st u)
    (enum : Enumerates E next) (ret : Returns E s t) (pos : 0<L) (opt : Exact E s t D) :
    u.g+1=D :=
  (a.shift enum (tight_shift ret pos)).shortest enum
    (admissible_exact E t L) pos opt (exact_last E t L)

-- 计数包括生成目标的父节点，完全展开的不计该父节点。
def log (st : State X) (u : Node X) := (u::st.history).map Node.x

theorem Found.fast (a : Found next (Geo.tight E t L) L s t (some true) n st u)
    (enum : Enumerates E next) (ret : Returns E s t) (pos : 0<L) (opt : Exact E s t D) :
    n+1=D ∧ u.g+1=D ∧ Chain E s (u::st.history) ⟨t,D⟩ ∧
    cardinal (st.history.map Node.x)=n ∧ cardinal (log st u)=D := by
  have b := a.shift enum (tight_shift ret pos)
  have tr := b.path.trace
  have iv := b.inv enum
  obtain ⟨g,chain,_⟩ := (ready_trace enum ret opt pos tr).selected iv ret opt pos b.chosen
  have len := a.tight_optimal enum ret pos opt
  have full := Tie.Trace.step tr (u:=u) b.chosen b.not_goal
  have cnt := trace_count enum ret opt pos full
  have Dn : n+1=D := by omega
  rw [Dn] at cnt
  exact ⟨Dn,len,.child chain (a.edge enum) len.symm,
    trace_count enum ret opt pos tr,cnt⟩

-- 浅优先在目标的任意前驱被选中前，必已穷尽每条最短路上余长至少二的状态。
theorem Found.before_shallow (a : Found next H L s t (some false) n st u)
    (enum : Enumerates E next) (adm : Admissible E H L t) (opt : Exact E s t D)
    (last : Last E t H L) (kn : Known st.history st.queue x k)
    (tail : Walk E x d t) (bound : k+d≤D) (long : 2≤d) :
    Witness st.history x k := by
  rcases kn with past|⟨v,hv,e,g⟩
  · exact past
  have price := opt.2 _ (a.walk enum)
  have low := Nat.mul_le_mul_left L price
  rw [Nat.mul_succ] at low
  have high := Nat.mul_le_mul_left L (show v.g+d≤D by omega)
  rw [Nat.mul_add] at high
  have app := adm _ _ tail
  have chosen : Best H L false st.queue u := a.chosen
  have key := chosen.2 v hv
  simp only [Before,Bool.false_eq_true,if_false,score,e,last _ a.not_goal (a.edge enum)] at key
  omega

theorem Found.shallow (a : Found next H L s t (some false) n st u)
    (enum : Enumerates E next) (adm : Admissible E H L t) (opt : Exact E s t D)
    (last : Last E t H L) (pre : Walk E s k x) (tail : Walk E x d t)
    (bound : k+d≤D) (long : 2≤d) : Witness st.history x k := by
  have iv := a.inv enum
  induction pre generalizing d with
  | root => exact a.before_shallow enum adm opt last iv.start tail bound long
  | @snoc j z x _ e ih =>
    obtain ⟨v,hv,vz,vg⟩ := ih (Walk.cons e tail) (by omega) (by omega)
    have kn := iv.children v hv x (by rw [vz]; exact e)
    obtain ⟨w,hw,wx,wg⟩ := a.before_shallow enum adm opt last kn tail (by omega) long
    exact ⟨w,hw,wx,by omega⟩

#print axioms Found.fast
#print axioms Found.shallow
end OptimalSearch.AStar.Early
