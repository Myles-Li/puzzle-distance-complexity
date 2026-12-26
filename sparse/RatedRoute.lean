-- 在带时序切换的具体表上执行预排、逐牌运输及精确收尾。
import sparse.RatedPipeline
namespace Rated
open SlideCore SlideCore.Finishing RatedLine SharedLine.Spot Freight
open SharedLine (Spot total total_mono total_add total_const total_change)

variable {n N H V t m : Nat} {safe : Cell → Prop}
  {sh sv : Spec} {dh dv : Nat → Nat} {G : Nat → Stage} {extra : Nat → Nat}
  {A B C D : Board} {p q : Cell} {F : Nat → Cell}

noncomputable def before (N : Nat) (G : Nat → Stage) (sh : Spec) (dh : Nat → Nat) (j : Nat) :=
  (G 0).h (pos sh dh N (slot (N-1-j)))
noncomputable def after (N : Nat) (G : Nat → Stage) (sv : Spec) (dv : Nat → Nat) (j : Nat) :=
  (G N).v (pos sv dv N (slot j))

theorem ready_before (w : Schedule n N H V safe sh dh sv dv G extra) (posN : 0<N) :
    ExactShift.Good n N (before N G sh dh) ∧
    ¬Covers N (before N G sh dh) ((G 0).blank 0) := by
  have g := w.mode 0 posN
  have v (j) (hj : j<N) := pos_valid g.horiz.bounds (x:=slot (N-1-j))
    (show N-1-j<N by omega) (Nat.le_refl N)
  refine ⟨⟨fun j hj => g.horiz.inside _ (v _ hj),?_⟩,?_⟩
  · intro i j hi hj e
    have r := g.horiz.inj _ _ (v i hi) (v j hj) e
    have k := Spot.slot.inj (pos_inj (g.horiz.bounds.ord _ (Nat.le_refl _)) _ _ r)
    omega
  · rintro ⟨j,hj,e⟩
    rw [g.start posN] at e
    obtain ⟨i,a,r,s,sum⟩ := g.common _ (slot 0) (v j hj) posN e
    have valid := v j hj
    rw [r] at valid
    change i<N at valid
    have := Spot.slot.inj s
    omega

theorem cover_cost (B : Board) (perm : IsBoard n B) (cells : ExactShift.Good n N F) :
    mass n B ≤ ExactShift.cost N F (fun j => B (F j)) + 2*n*(n*n-N) := by
  obtain ⟨L,ok,old⟩ := ExactShift.extend_list cells
  let M := fun i => B (L i)
  have valid : ExactShift.Good n (n*n) M := by
    refine ⟨fun i hi => perm.valid _ (ok.valid i hi),?_⟩
    intro i j hi hj e
    exact ok.inj i j hi hj (perm.inj _ _ (ok.valid i hi) (ok.valid j hj) e)
  have cost := ExactShift.fill_cost ok valid (bounded cells.inj cells.valid) old
    (g:=fun j => B (F j)) (fun _ hi => congrArg B (old _ hi))
  have u := inc_total (square_sep n) (g:=L) (fun _ hi => ok.full (square_inside hi))
    (fun p => dist p (B p))
  exact Nat.le_trans u cost

theorem residual_cost (hn : 5≤n) (perm : IsBoard n A) (labels : ExactShift.Good n N F)
    (h : Run n A B p q t) (sol : Run n A id p p m)
    (Z : Nat → Cell) (sent : ∀ j, j<N → B (Z j)=A (F j)) :
    Run n B id q p (3000000*(ExactShift.cost N Z (fun j => A (F j)) + n*(n*n-N) + n*n)) := by
  have r := h.reverse.trans sol
  have valid := perm.moves h
  have all : ExactShift.Good n N Z := by
    constructor
    · intro j hj
      by_cases eq : B (Z j)=Z j
      · rw [←eq,sent _ hj];exact perm.valid _ (labels.valid j hj)
      · exact (reached r).2.1 _ eq
    · intro i j hi hj e
      have k := congrArg B e
      rw [sent _ hi,sent _ hj] at k
      exact labels.inj i j hi hj (perm.inj _ _ (labels.valid i hi) (labels.valid j hj) k)
  have price := cover_cost B valid all
  have c : ExactShift.cost N Z (fun j => B (Z j)) =
      ExactShift.cost N Z (fun j => A (F j)) := by
    apply total_change
    intro i hi
    dsimp only
    rw [sent _ hi]
  rw [c,Nat.mul_assoc] at price
  obtain ⟨C,walk⟩ := walk_to h.dst h.src (dist_cap h.dst h.src) B
  have u := mass_run walk
  have low : md n C p ≤ mass n C := by
    apply total_mono
    intro i _
    dsimp only
    split <;> omega
  have endRun := ExactShift.exact_solve hn (walk.reverse.trans r)
  have nn := Nat.mul_le_mul_left n (show 2≤n by omega)
  rw [Nat.mul_comm n 2] at nn
  clear c
  exact (walk.trans endRun).weaken (by omega)

noncomputable def workPrice (N : Nat) (G : Nat → Stage) (sh : Spec) (dh : Nat → Nat)
    (sv : Spec) (dv : Nat → Nat) (extra : Nat → Nat) :=
  total N (fun t => eventCost 2992 N sh dh sv dv (G t) t + extra t)

theorem solve (w : Schedule n N H V safe sh dh sv dv G extra) (posN : 0<N)
    (len : N+3≤n*n) (labels : ExactShift.Good n N F)
    (neq : ¬Covers N F ((G 0).blank 0))
    (sol : Run n A id ((G 0).blank 0) ((G 0).blank 0) m) :
    Run n A id ((G 0).blank 0) ((G 0).blank 0)
      (workPrice N G sh dh sv dv extra + 3000000*(
        ExactShift.cost N F (before N G sh dh) +
        ExactShift.cost N (after N G sv dv) (fun i => A (F i)) +
        2*(n*(n*n-N)+n*n))) := by
  obtain ⟨ok,ng⟩ := ready_before w posN
  obtain ⟨B,pre,start⟩ := ExactShift.partial_sort w.size labels ok w.began neq ng len A
  have source : ∀ j, j < N → B ((G 0).h (pos sh dh N (slot j))) = A (F (N-1-j)) := by
    intro j hj
    have e := start (N-1-j) (by omega)
    rw [before,show N-1-(N-1-j)=j by omega] at e
    exact e
  obtain ⟨C,h,done⟩ := pipeline (goods:=fun j => A (F j)) w source
  have ending := residual_cost w.size (of_sol sol) labels (pre.trans h) sol (after N G sv dv) done
  refine ((pre.trans h).trans ending).weaken ?_
  unfold workPrice
  omega

#print axioms solve
end Rated
