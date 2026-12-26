-- SPDX-License-Identifier: MIT
-- 浅层优先只需在终点出队时生效。任意可采纳估价都迫使展开整个最短路区间的非终点。
import TieRun
import BothSearch
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

def Between (E : X → X → Prop) (s t : X) (D : Nat) (x : X) :=
  ∃ k d, Walk E s k x ∧ Walk E x d t ∧ k+d=D

theorem known_before (iv : Inv E s t st) (adm : Admissible E h scale t)
    (lower : ∀ k, Walk E s k t → D≤k)
    (best : Best h scale false st.queue u) (goal : u.x=t)
    (kn : Known st.history st.queue x k)
    (suffix : Walk E x d t) (within : k+d≤D) (positive : 0<d) :
    Witness st.history x k := by
  rcases kn with past|⟨v,hv,e,g⟩
  · exact past
  have p := iv.queueOk.1 u best.1
  rw [goal] at p
  have price := lower _ p
  have low := Nat.mul_le_mul_left scale price
  have high := Nat.mul_le_mul_left scale (show v.g+d≤D by omega)
  rw [Nat.mul_add] at high
  have app := adm _ _ suffix
  have key := best.2 v hv
  simp only [Before,Bool.false_eq_true,if_false,score,e] at key
  omega

theorem all_before (iv : Inv E s t st) (adm : Admissible E h scale t)
    (lower : ∀ k, Walk E s k t → D≤k)
    (best : Best h scale false st.queue u) (goal : u.x=t)
    (l : Walk E s k x) (r : Walk E x d t) (within : k+d≤D) (positive : 0<d) :
    Witness st.history x k := by
  induction l generalizing d with
  | root => exact known_before iv adm lower best goal iv.start r within positive
  | @snoc j z x _ e ih =>
    obtain ⟨a,ha,ax,ag⟩ := ih (Walk.cons e r) (by omega) (by omega)
    have kn := iv.children a ha x (by rw [ax]; exact e)
    obtain ⟨b,hb,bx,bg⟩ := known_before iv adm lower best goal kn r (by omega) positive
    exact ⟨b,hb,bx,by omega⟩

variable [DecidableEq X]

theorem shallow_cover (enum : Enumerates E next) (adm : Admissible E h scale t)
    (lower : ∀ k, Walk E s k t → D≤k)
    (prior : PrefixRun next h scale s t n st)
    (best : Best h scale false st.queue u) (goal : u.x=t)
    (middle : Between E s t D x) (other : x≠t) :
    x∈st.history.map Node.x := by
  obtain ⟨k,d,l,r,dist⟩ := middle
  have pos : 0<d := by
    cases r with
    | root => exact False.elim (other rfl)
    | snoc => omega
  obtain ⟨v,hv,e,_⟩ := all_before (run_inv enum prior) adm lower best goal l r
    (Nat.le_of_eq dist) pos
  exact List.mem_map.mpr ⟨v,hv,e⟩

theorem shallow_many (enum : Enumerates E next) (adm : Admissible E h scale t)
    (lower : ∀ k, Walk E s k t → D≤k)
    (done : Done next h scale s t false n st u)
    (out : I → X) (inj : ∀ i j, out i=out j → i=j)
    (many : ∀ i, Between E s t D (out i) ∧ out i≠t)
    (codes : List I) (clean : Distinct codes) :
    codes.length≤cardinal (st.history.map Node.x) :=
  count_codes inj clean _ (fun i => shallow_cover enum adm lower done.path.prefixRun
    done.chosen done.goal (many i).1 (many i).2)

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.shallow_cover
#print axioms OptimalSearch.AStar.Tie.shallow_many
