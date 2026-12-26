-- 当空格在锚点时，选择行序最小的未完目标，开新一圈。行序差上界支付锚点间跳距。
import sparse.PlaceState
namespace LocalPlacement
open SlideCore SlideNet SharedLine SharedGrid Freight
variable {n k N i j : Nat} {g x z labels : Seq} {b p q r : Cell} {A B : Board}

theorem old_allowed (h : State n k N b g x r (anchor k r)) (hi : i < N) :
    allowed n k b (x i) := (h.old i hi).resolve_right (h.empty i hi)

theorem open_root (w : Width n k) (g0 : Homes n k N b g)
    (h : State n k N b g x r (anchor k r)) (a : Holds N labels x A)
    (hj : j < N) (ne : x j ≠ g j)
    (least : ∀ i, i < N → x i ≠ g i → rowRank n (g j) ≤ rowRank n (g i)) :
    ∃ B z d, Run n A B (anchor k r) (g j) (12000*d) ∧
      State n k N b g z (g j) (g j) ∧ Holds N labels z B ∧ bad g z N ≤ bad g x N ∧
      d + energy n N g z (g j) ≤ energy n N g x r + 42*k := by
  have ok := range_ok g0 hj
  have atRoot := anchor_ok w h.root
  have next := anchor_ok w ok.1
  obtain ⟨C,r1,e1⟩ := jump_here w atRoot.1 next.1 atRoot.2.1 next.2.1 A
  have held : Holds N labels x C := by
    intro i hi
    have good := old_allowed h hi
    rw [e1 _ (Or.inl good.2.1),sw_fixed _ (allowed_ne w good r) (allowed_ne w good (g j)),a i hi]
  obtain ⟨B,r2,e2⟩ := jump_here w next.1 ok.1 next.2.1 (Or.inl ok.2.1) C
  let z := moved (anchor k (g j)) (g j) x
  have clear : ∀ i, i < N → x i ≠ anchor k (g j) := fun _ hi => allowed_ne w (old_allowed h hi) _
  have before : State n k N b g x (g j) (anchor k (g j)) :=
    ⟨ok.1,Or.inr rfl,fun i hi => Or.inl (old_allowed h hi),clear,h.sep,least⟩
  have keep : ∀ i, i < N → x i = g i → z i = g i := by
    intro i hi eq
    have different : x i ≠ g j := by
      intro yes
      have ij := g0.distinct i j hi hj (eq.symm.trans yes)
      subst i
      exact ne eq
    dsimp only [z]
    rw [moved_now (clear i hi),if_neg different,eq]
  refine ⟨B,z,toll k (anchor k r) (anchor k (g j)) + toll k (anchor k (g j)) (g j),
    ?_,?_,moved_holds w before (Or.inl ok) held e2,bad_same keep,?_⟩
  · rw [Nat.mul_add]; exact r1.trans r2
  · exact ⟨ok.1,Or.inl ok,fun i hi => moved_live (before.old i hi) before.now (clear i hi) _,
      fun i hi => moved_clear (clear i hi) (Ne.symm (allowed_ne w ok _)),moved_sep h.sep _ _,
      fun i hi neq => least i hi (fun eq => neq (keep i hi eq))⟩
  · have cost : travel z g N ≤ travel x g N + dist (anchor k (g j)) (g j) :=
      lift_cost h.sep clear g _
    have up := rank_dist h.root ok.1 (h.least j hj ne)
    have rank := rank_le ok.1
    have t := tri (anchor k r) r (anchor k (g j))
    have u := tri r (g j) (anchor k (g j))
    rw [dist_symm (anchor k r) r] at t

    have a2 := next.2.2
    rw [dist_symm] at a2
    have e := dist_symm (g j) (anchor k (g j))
    unfold energy toll
    omega

def AllGoals (n k N : Nat) (b : Cell) (g : Seq) := ∀ p, allowed n k b p → Covers N g p

theorem prepare (w : Width n k) (g0 : Homes n k N b g)
    (all : AllGoals n k N b g) (h : State n k N b g x r p)
    (a : Holds N labels x A) (fresh : ∃ j, j < N ∧ x j ≠ g j) :
    ∃ B z u j d, j < N ∧ Run n A B p (g j) (12000*d) ∧
      State n k N b g z u (g j) ∧ Holds N labels z B ∧ bad g z N ≤ bad g x N ∧
      d + energy n N g z u ≤ energy n N g x r + 42*k := by
  rcases h.now with ok|eq
  · obtain ⟨j,hj,e⟩ := all p ok
    subst p
    exact ⟨A,x,r,j,0,hj,.stop ok.1,h,a,Nat.le_refl _,by omega⟩
  · subst p
    obtain ⟨j,⟨hj,neq⟩,low⟩ := minimum (fun i => rowRank n (g i)) fresh
    obtain ⟨B,z,d,q⟩ := open_root w g0 h a hj neq (fun i hi ne => low i ⟨hi,ne⟩)
    exact ⟨B,z,g j,j,d,hj,q⟩

theorem reduce (w : Width n k) (g0 : Homes n k N b g)
    (all : AllGoals n k N b g) (h : State n k N b g x r p)
    (a : Holds N labels x A) (fresh : ∃ j, j < N ∧ x j ≠ g j) :
    ∃ B z u q d, Run n A B p q (12000*d) ∧ State n k N b g z u q ∧
      Holds N labels z B ∧ bad g z N < bad g x N ∧
      d + energy n N g z u ≤ energy n N g x r + 51*k := by
  obtain ⟨C,y,u,j,d,hj,r1,mid,ok,count,energy1⟩ := prepare w g0 all h a fresh
  obtain ⟨B,z,q,r2,last,exactB,count2,energy2⟩ := serve_target w mid hj ok
  refine ⟨B,z,u,q,d + toll k (g j) q,?_,last,exactB,by omega,by omega⟩
  rw [Nat.mul_add]
  exact r1.trans r2

theorem solve_remaining (w : Width n k) (g0 : Homes n k N b g)
    (all : AllGoals n k N b g) (h : State n k N b g x r p)
    (a : Holds N labels x A) (blank : inside n b) (sb : Safe k b)
    (m : Nat) (budget : bad g x N ≤ m) :
    ∃ B, Run n A B p b (12000*(energy n N g x r + m*(51*k) + 2*n+9*k)) ∧
      Holds N labels g B := by
  induction m using Nat.strongInductionOn generalizing x r p A with
  | ind m ih =>
    by_cases fresh : ∃ j, j < N ∧ x j ≠ g j
    · obtain ⟨C,y,u,q,d,run,mid,ok,less,cost⟩ := reduce w g0 all h a fresh
      obtain ⟨B,r2,done⟩ := ih (bad g y N) (by omega) mid ok (Nat.le_refl _)
      have bnd := Nat.mul_le_mul_right (51*k) (show bad g y N+1 ≤ m from by omega)
      rw [Nat.succ_mul] at bnd
      refine ⟨B,(run.trans r2).weaken ?_,done⟩
      rw [← Nat.mul_add]
      apply Nat.mul_le_mul_left
      omega
    · have here := h.now.ok w h.root
      obtain ⟨B,r2,clean⟩ := jump_here w here.1 blank here.2 (Or.inl sb) A
      have cap := dist_cap here.1 blank
      have haveCost := Nat.zero_le (m*(51*k))
      refine ⟨B,r2.weaken (Nat.mul_le_mul_left _ (by unfold toll;omega)),?_⟩
      intro j hj
      have eq : x j = g j := Classical.byContradiction (fun ne => fresh ⟨j,hj,ne⟩)
      rw [clean _ (Or.inl (g0.safe j hj)),sw_fixed _ (by rw [←eq];exact h.empty j hj)
        (g0.full j hj),← eq,a j hj]

#print axioms solve_remaining
end LocalPlacement

