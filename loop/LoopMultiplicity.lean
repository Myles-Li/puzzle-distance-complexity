-- 最短解逐个计步且保留时间顺序。每一个最优点序的纤维大小完全相同。
import LoopRowFactor
namespace LoopLock.Counting
open LoopLock.Normal

def Best (vs : List Int) (es : List Slot) (pi : List Int) : Prop :=
  Order vs pi ∧ pieces es pi=pc vs es

def Fibre (n : Int) (vs : List Int) (es : List Slot) (cap : Nat)
    (pi : List Int) (w : Word) : Prop :=
  ∃ rs, FixedRows vs cap pi rs ∧ Trace n (graphRows vs cap) (graphBits n vs es cap) zeroVec rs w

def multiplier (m cap p : Nat) : Nat :=
  (fact cap)^(m+2) * (fact (2*cap-2))^(m-p) * (fact (2*cap))^(p-1)

variable {n : Int} {vs pi : List Int} {es : List Slot} {cap a : Nat} {w : Word}

theorem best_finite (d : distinct vs) (es : List Slot) : ∃ a, Counts (Best vs es) a :=
  (perm_size d).subset (fun pi => pieces es pi=pc vs es)

theorem Fibre.read (z : Fibre n vs es cap pi w) : orderOf vs cap w=pi := by
  obtain ⟨rs,t,_,_,e⟩ := z
  rw [orderOf,sequence,e,t.2]

theorem fibre_iff : NormalWord n vs es cap w ↔
    ∃ pi, Best vs es pi ∧ Fibre n vs es cap pi w := by
  constructor
  · intro t
    exact ⟨_,⟨t.order,t.optimal⟩,_,⟨t.each,rfl⟩,t.legal,t.route,rfl⟩
  · rintro ⟨pi,⟨o,z⟩,t⟩
    have eq := t.read
    subst pi
    obtain ⟨rs,h,l,c,e⟩ := t
    subst rs
    exact ⟨l,h.1,c,o,z⟩

theorem fibre_count (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (b : Best vs es pi) :
    Counts (Fibre n vs es cap pi) (multiplier vs.length cap (pc vs es)) := by
  have p := g.cap_ge
  have z := (fixed_count g.points (by omega) b.1 (cap:=cap)).union
    (P:=Trace n (graphRows vs cap) (graphBits n vs es cap) zeroVec)
    (k:=verticalFactor vs.length cap (pc vs es))
    (fun rs t => trace_factor g h m t.1 (by rw [t.2]; exact b.1) (by rw [t.2]; exact b.2))
    (fun _ _ _ _ _ u v => u.2.2.symm.trans v.2.2)
  unfold multiplier
  unfold verticalFactor at z
  rw [Nat.pow_add]
  simp only [Nat.mul_assoc] at z ⊢
  exact z

theorem normal_count (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (c : Counts (Best vs es) a) :
    Counts (NormalWord n vs es cap) (a*multiplier vs.length cap (pc vs es)) := by
  have t := c.union (P:=Fibre n vs es cap) (fun _ => fibre_count g h m)
    (fun _ _ _ _ _ u v => u.read.symm.trans v.read)
  exact t.replace (fun _ => fibre_iff.symm)

theorem solution_count (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (pr : Private vs es cap) (c : Counts (Best vs es) a) :
    Counts (Optimal n (graphBoard n vs es cap))
      (a * ((fact cap)^(vs.length+2) * (fact (2*cap-2))^(vs.length-pc vs es) *
        (fact (2*cap))^(pc vs es-1))) := by
  have t := (normal_count g h m c).image undo
    (fun _ _ _ _ e => by simpa only [undo_undo] using congrArg undo e)
  apply t.replace
  intro w
  rw [canonical_solution g h m pr]
  constructor
  · rintro ⟨u,q,rfl⟩; rw [undo_undo]; exact q
  · intro z; exact ⟨_,z,(undo_undo w).symm⟩

theorem exact_cardinality (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (pr : Private vs es cap) :
    ∃ a, Counts (Best vs es) a ∧ ∀ k,
      Counts (Optimal n (graphBoard n vs es cap)) k ↔
        k=a*multiplier vs.length cap (pc vs es) := by
  obtain ⟨a,c⟩ := best_finite g.points es
  have t := solution_count g h m pr c
  refine ⟨a,c,?_⟩
  intro k
  exact ⟨fun z => z.unique t,fun e => e.symm ▸ t⟩

#print axioms fibre_count
#print axioms solution_count
#print axioms exact_cardinality
end LoopLock.Counting
