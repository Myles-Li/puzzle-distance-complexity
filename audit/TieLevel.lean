-- SPDX-License-Identifier: MIT
-- 精确估价下，队中最高 g 的某个记录是最短路前缀。已展开记录全在这一级之下。
import TieExtrema
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace OptimalSearch.AStar.Tie
variable {X I : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {h : X → Nat} {scale C D k d n : Nat} {st : State X} {u v : Node X}
  {deep : Bool} {q : List (Node X)}

structure Level (E : X → X → Prop) (s t : X) (D k : Nat) (st : State X) : Prop where
  past : ∀ v∈st.history, v.g<k
  cap : ∀ v∈st.queue, v.g≤k
  best : ∃ v∈st.queue, v.g=k ∧ OptimalNode E s t D v

theorem Level.le (l : Level E s t D k st) : k≤D := by
  obtain ⟨v,_,g,_,d,_,len⟩ := l.best
  omega

theorem level_start (opt : Exact E s t D) :
    Level E s t D 0 (init s) :=
  ⟨by simp [init],(ready_start opt).cap,(ready_start opt).openPath⟩

theorem Level.highest (l : Level E s t D k st) (iv : Inv E s t st)
    (opt : Exact E s t D) (ret : Returns E s t) (pos : 0<scale)
    (chosen : Best (exactH E t scale) scale true st.queue u) : u.g=k := by
  obtain ⟨v,hv,g,mid⟩ := l.best
  have a := l.cap u chosen.1
  have hit := minimum_interval iv ret opt pos chosen.least
  have b := chosen.2 v hv
  rw [Before,hit.key opt,mid.key opt] at b
  have c : v.g≤u.g := (b.resolve_left (Nat.lt_irrefl _)).2
  omega

theorem obtain_at (iv : Inv E s t st) (opt : Exact E s t D)
    (bound : ∀ v∈st.history, v.g<k) (kn : Known st.history st.queue x k)
    (r : Walk E x d t) (eq : k+d=D) :
    ∃ v∈st.queue, v.g=k ∧ OptimalNode E s t D v := by
  rcases kn with ⟨v,hv,rfl,_⟩|⟨v,hv,rfl,g⟩
  · have := bound _ hv
    have := opt.2 _ ((iv.pastOk _ hv).join r)
    omega
  have w := iv.queueOk.1 v hv
  have := opt.2 _ (w.join r)
  exact ⟨v,hv,by omega,w,d,r,by omega⟩

variable [DecidableEq X]

theorem Level.advance (l : Level E s t D k st) (iv : Inv E s t st)
    (enum : Enumerates E next) (opt : Exact E s t D)
    (hit : u∈st.queue) (good : OptimalNode E s t D u) (more : u.x≠t) :
    ∃ j, k≤j ∧ j≤k+1 ∧ (u.g=k → j=k+1) ∧ Level E s t D j (expand next st u) := by
  have after := after_expand enum iv hit more
  have high := l.cap u hit
  by_cases same : u.g=k
  · have past : ∀ v∈(expand next st u).history, v.g<k+1 := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl|m
      · omega
      exact Nat.lt_succ_of_lt (l.past _ m)
    refine ⟨k+1,by omega,by omega,by intro; rfl,past,?_,?_⟩
    · intro v hv
      rcases generated enum hv with old|⟨_,inc⟩
      · exact Nat.le.step (l.cap _ old)
      omega
    obtain ⟨_,d,r,len⟩ := good
    have pos : 0<d := by
      cases r with
      | root => exact False.elim (more rfl)
      | snoc => omega
    obtain ⟨y,b,e,w,eq⟩ := split_first r pos
    have kn := after.children u (List.mem_cons_self _ _) y e
    rw [same] at kn
    exact obtain_at after opt past kn w (by omega)
  have past : ∀ v∈(expand next st u).history, v.g<k := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|m
    · omega
    exact l.past _ m
  refine ⟨k,by omega,by omega,by intro; contradiction,past,?_,?_⟩
  · intro v hv
    rcases generated enum hv with old|⟨_,inc⟩
    · exact l.cap _ old
    omega
  obtain ⟨v,hv,g,_,d,r,len⟩ := l.best
  have seen : Known st.history st.queue v.x k := .inr ⟨v,hv,rfl,Nat.le_of_eq g⟩
  have kn : Known (expand next st u).history (expand next st u).queue v.x k :=
    batch_preserves _ _ (known_after_pop iv.queueOk.2.2 hit seen)
  exact obtain_at after opt past kn r (by omega)

end OptimalSearch.AStar.Tie
#print axioms OptimalSearch.AStar.Tie.Level.advance
