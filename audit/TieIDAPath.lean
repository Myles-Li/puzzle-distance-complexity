-- SPDX-License-Identifier: MIT
-- IDA* 精确估价阈值内的每个可达帧均处在最短路上，有解后继必不被路径消环剪去。
import TieDeep
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.IDAStar.Perfect
open AStar.Tie Relative
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {scale D k d n : Nat} {prune : Bool} {u v : Frame X} {l : List (Frame X)}

inductive Route (E : X → X → Prop) : Frame X → List (Frame X) → Frame X → Prop where
  | done (u) : Route E u [] u
  | step {u v y l} (e : E u.x y) (rest : Route E (child u y) l v) :
      Route E u (u::l) v

theorem Route.size (p : Route E u l v) : u.g+l.length=v.g := by
  induction p with
  | done => rfl
  | step _ _ ih =>
    simp only [child,List.length_cons] at *
    omega

def Good (E : X → X → Prop) (s : X) (u : Frame X) :=
  Walk E s u.g u.x ∧ ∀ x∈u.past, ∃ k, k<u.g ∧ Walk E s k x

def Fits (E : X → X → Prop) (t : X) (D : Nat) (u : Frame X) :=
  ∃ d, Walk E u.x d t ∧ u.g+d=D

theorem Good.child_ok (a : Good E s u) (e : E u.x y) : Good E s (child u y) := by
  refine ⟨.snoc a.1 e,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact ⟨u.g,Nat.lt_succ_self _,a.1⟩
  obtain ⟨k,low,path⟩ := a.2 x h
  exact ⟨k,Nat.lt_succ_of_lt low,path⟩

theorem price_iff (ret : Returns E s t) (opt : Exact E s t D)
    (pos : 0<scale) (a : Good E s u) :
    key (exactH E t scale) scale u≤scale*D ↔ Fits E t D u := by
  obtain ⟨d,w⟩ := ret _ _ a.1
  obtain ⟨r,low⟩ := distance_exact w
  have cmp := opt.2 _ (a.1.join r)
  unfold key exactH
  rw [←Nat.mul_add]
  constructor
  · intro h
    exact ⟨_,r,Nat.le_antisymm (Nat.le_of_mul_le_mul_left h pos) cmp⟩
  rintro ⟨k,p,e⟩
  have := low k p
  exact Nat.mul_le_mul_left _ (by omega)

variable [DecidableEq X]

theorem has_next (enum : Enumerates E next) (opt : Exact E s t D) (a : Good E s u)
    (hit : Fits E t D u) (more : u.x≠t) (prune : Bool) :
    ∃ v∈sons next prune u, Fits E t D v := by
  obtain ⟨d,p,eq⟩ := hit
  have pos : 0<d := by
    cases p with
    | root => exact False.elim (more rfl)
    | snoc => omega
  obtain ⟨y,k,e,w,len⟩ := split_first p pos
  have away : y∉u.x::u.past := by
    intro hy
    rcases List.mem_cons.mp hy with rfl|h
    · have := opt.2 _ (a.1.join w)
      omega
    obtain ⟨g,cheap,path⟩ := a.2 _ h
    have := opt.2 _ (path.join w)
    omega
  refine ⟨child u y,?_,k,w,?_⟩
  · apply List.mem_map.mpr
    exact ⟨y,List.mem_filter.mpr ⟨(enum _ _).mpr e,decide_eq_true (fun _ => away)⟩,rfl⟩
  simp only [child]
  omega

end OptimalSearch.IDAStar.Perfect
#print axioms OptimalSearch.IDAStar.Perfect.has_next
#print axioms OptimalSearch.IDAStar.Perfect.price_iff
