-- SPDX-License-Identifier: MIT
-- 第一次展开目标前驱时，优先小 g 保证已遍历所有距目标至少两步的最短路状态。
import TieGuard
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X : Type} {E : X → X → Prop} {s t x : X} {next : X → List X}
  {h : X → Nat} {scale D k d n r : Nat} {st : State X} {u v : Node X}

theorem known_smaller (adm : Admissible E h scale t)
    (best : Best h scale false st.queue u) (price : score h scale u = scale*D)
    (kn : Known st.history st.queue x k)
    (suffix : Walk E x d t) (within : k+d≤D) (less : k<u.g) :
    Witness st.history x k := by
  rcases kn with past|⟨v,hv,e,g⟩
  · exact past
  have high := Nat.mul_le_mul_left scale (show v.g+d≤D by omega)
  rw [Nat.mul_add] at high
  have app := adm _ _ suffix
  have key := best.2 v hv
  rw [Before,price] at key
  simp only [Bool.false_eq_true,if_false,score,e] at key
  omega

theorem all_smaller (iv : Inv E s t st) (adm : Admissible E h scale t)
    (best : Best h scale false st.queue u) (price : score h scale u = scale*D)
    (l : Walk E s k x) (r : Walk E x d t) (within : k+d≤D) (less : k<u.g) :
    Witness st.history x k := by
  induction l generalizing d with
  | root => exact known_smaller adm best price iv.start r within less
  | @snoc j z x _ e ih =>
    obtain ⟨a,ha,ax,ag⟩ := ih (Walk.cons e r) (by omega) (by omega)
    have kn := iv.children a ha x (by rw [ax]; exact e)
    obtain ⟨b,hb,bx,bg⟩ := known_smaller adm best price kn r (by omega) (by omega)
    exact ⟨b,hb,bx,by omega⟩

variable [DecidableEq X]

inductive Cold (next : X → List X) (h : X → Nat) (scale : Nat)
    (s t : X) : Nat → State X → Prop where
  | start : Cold next h scale s t 0 (init s)
  | step {n : Nat} {st : State X} {u : Node X}
      (prior : Cold next h scale s t n st)
      (picked : pick h scale false st.queue=some u)
      (best : Best h scale false st.queue u) (clear : Clear st t) :
      Cold next h scale s t (n+1) (expand next st u)

theorem Cold.early (p : Cold next h scale s t n st) :
    Early next h scale s t n st := by
  induction p with
  | start => exact .start
  | step _ pick best clear ih => exact .step ih pick best (clear _ best.1)

theorem Cold.priority (p : Cold next h scale s t n st) :
    Priority next h scale s t n st := by
  induction p with
  | start => exact .start
  | step _ _ best clear ih => exact .step ih best.least (fun v hv => clear v hv.1)

theorem Cold.take (p : Cold next h scale s t n st) {i : Nat} (small : i≤n) :
    ∃ f, Cold next h scale s t i f := by
  induction p with
  | start =>
    obtain rfl : i=0 := by omega
    exact ⟨_,.start⟩
  | @step n st u prev picked best clear ih =>
    by_cases lo : i≤n
    · exact ih lo
    obtain rfl : i=n+1 := by omega
    exact ⟨_,.step prev picked best clear⟩

theorem Cold.replay (e : Cold next h scale s t n st) (fuel left : Nat) :
    guarded next h scale t (n+fuel) (n+left) (init s) =
      guarded next h scale t fuel left st := by
  induction e generalizing fuel left with
  | start => simp [init]
  | @step n st u _ picked best clear ih =>
    rw [show n+1+fuel=n+(fuel+1) by omega,show n+1+left=n+(left+1) by omega,ih]
    simp [guarded,clear.not_mem,picked,clear _ best.1]

theorem cold_last (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale) {fuel : Nat}
    (e : Cold next (exactH E t scale) scale s t n st)
    (clear : Clear st t) (room : remaining next s D st < fuel) :
    ∃ m f v, Cold next (exactH E t scale) scale s t m f ∧ Clear f t ∧
      pick (exactH E t scale) scale false f.queue=some v ∧
      Best (exactH E t scale) scale false f.queue v ∧ v.g+1=D := by
  induction fuel generalizing n st with
  | zero => omega
  | succ fuel ih =>
    have iv := e.early.trace.inv enum
    have adm := admissible_exact E t scale
    rcases choice (exactH E t scale) scale false st.queue with empty|⟨u,picked,best⟩
    · obtain ⟨v,hv,_⟩ := nonempty iv adm opt.1
      rw [empty] at hv
      contradiction
    by_cases last : u.g+1=D
    · exact ⟨n,st,u,e,clear,picked,best,last⟩
    have w := consumes enum iv adm pos opt.1 best.least

    obtain ⟨r,level⟩ := level_of_prefix enum ret opt pos e.early.trace.prefixRun
    have high := (level.clear iv opt).mp clear
    have bound := level.cap _ best.1
    apply ih (.step e picked best clear) _ (by omega)
    intro v hv eq
    rcases generated enum hv with old|⟨edge,g⟩
    · exact clear _ old eq
    rw [eq] at edge
    have := opt.2 _ (.snoc (iv.queueOk.1 _ best.1) edge)
    omega

theorem far_list (enum : Enumerates E next) (ret : Returns E s t)
    (opt : Exact E s t D) (pos : 0<scale)
    (tr : PrefixRun next (exactH E t scale) scale s t n st) (clear : Clear st t)
    (best : Best (exactH E t scale) scale false st.queue u) (last : u.g+1=D) :
    FarList E s t D (st.history.map Node.x) := by
  have iv := run_inv enum tr
  obtain ⟨r,level⟩ := level_of_prefix enum ret opt pos tr
  have lt := (level.clear iv opt).mp clear
  have hit := minimum_interval iv ret opt pos best.least
  refine ⟨past_no_repeat enum ret opt pos tr,?_⟩
  intro x
  refine ⟨level.all_far lt (past_interval enum ret opt pos tr) x,?_⟩
  rintro ⟨a,b,p,q,len,big⟩
  obtain ⟨v,hv,e,_⟩ := all_smaller iv (admissible_exact E t scale) best
    (hit.key opt scale) p q (by omega) (by omega)
  exact List.mem_map.mpr ⟨v,hv,e⟩

theorem start_clear (opt : Exact E s t D) (diff : 0<D) : Clear (init s) t := by
  intro v hv e
  simp [init] at hv
  subst v
  change s=t at e
  subst t
  have := opt.2 0 .root
  omega

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.far_list
#print axioms OptimalSearch.AStar.Tie.cold_last
