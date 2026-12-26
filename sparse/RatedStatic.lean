-- 证书只含初盘、实线布局、事件、窗口和静态费用。结论不给任何中途状态作为假设。
import sparse.RatedReach
namespace Rated
open SlideCore RatedLine SharedLine.Spot TimedDrain Freight
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse one_sparse)
open SlideNet (straight)
open ExactShift (cost)

variable {n N H V t m : Nat} {safe : Cell → Prop}
  {sh sv s : Spec} {dh dv d : Nat → Nat} {G : Nat → Stage} {extra : Nat → Nat}
  {A B C : Board} {p q : Cell} {F U T Z : Nat → Cell}

theorem cost_tri (N : Nat) (F U T : Nat → Cell) :
    cost N F T ≤ cost N F U + cost N U T := by
  unfold cost
  rw [←total_add]
  apply total_mono
  intro j _
  exact tri _ _ _

theorem cost_sym (N : Nat) (F U : Nat → Cell) :
    cost N F U = cost N U F := by
  apply total_change
  intro j _
  exact dist_symm _ _

theorem cost_reindex (N : Nat) (F U : Nat → Cell) :
    cost N (fun j => F (N-1-j)) (fun j => U (N-1-j)) = cost N F U :=
  total_reverse N (fun j => dist (F j) (U j))

theorem track (w : Run n A B p q m) (ok : ExactShift.Good n N F)
    (clear : ¬Covers N F p) :
    ∃ Z, ExactShift.Good n N Z ∧ ¬Covers N Z q ∧
      (∀ j, j<N → B (Z j)=A (F j)) ∧ cost N F Z ≤ m := by
  induction w generalizing F with
  | stop =>
    exact ⟨F,ok,clear,fun _ _ => rfl,by simp [cost,dist,SharedLine.zero_total]⟩
  | @step A B p q b k hp hq adj _w ih =>
    let R := fun j => exchange p q (F j)
    have good : ExactShift.Good n N R := by
      refine ⟨fun i hi => exchange_ok hp hq (ok.valid _ hi),?_⟩
      intro i j hi hj eq
      have k := congrArg (exchange p q) eq
      simp only [R,exchange_twice] at k
      exact ok.inj _ _ hi hj k
    have avoid : ¬Covers N R q := by
      rintro ⟨i,hi,eq⟩
      have u := congrArg (exchange p q) eq
      rw [show R i=exchange p q (F i) by rfl,exchange_twice] at u
      have ne : q≠p := by intro z;simp [z,dist] at adj
      exact clear ⟨i,hi,by simpa [exchange,ne] using u⟩
    have stepCost : cost N F R ≤ 1 := by
      have move (j : Nat) (hj : j<N) : dist (F j) (R j) = if F j=q then 1 else 0 := by
        have ne : F j ≠ p := fun h => clear ⟨j,hj,h⟩
        by_cases eq : F j=q
        · simp only [R,exchange,if_neg ne,if_pos eq,eq,if_true]
          rw [dist_symm,adj]
        simp [R,exchange,ne,eq,dist]
      apply one_sparse
      · intro i hi;rw [move i hi];split <;>omega
      intro i j hi hj u v
      rw [move i hi] at u
      rw [move j hj] at v
      split at u
      · rename_i ei
        split at v
        · rename_i ej
          exact ok.inj _ _ hi hj (ei.trans ej.symm)
        · omega
      · omega
    obtain ⟨Z,okZ,blank,done,price⟩ := ih good avoid
    refine ⟨Z,okZ,blank,?_,Nat.le_trans (cost_tri _ F R Z) (by omega)⟩
    intro j hj
    simpa only [swap,R,exchange_twice] using done j hj

theorem short_list (ok : ExactShift.Good n N F) (clear : ¬Covers N F p) (A : Board) :
    cost N F (fun j => A (F j)) ≤ md n A p := by
  refine Nat.le_trans (total_mono N ?_)
    (below_whole ok.inj ok.valid (fun x => if x=p then 0 else dist x (A x)))
  intro j hj
  have ne : F j ≠ p := fun h => clear ⟨j,hj,h⟩
  simp [ne]

def markCost (N : Nat) (A : Board) (F U T : Nat → Cell) :=
  cost N F U + cost N T (fun j => A (F j))

theorem via_refs (ok : ExactShift.Good n N F) (clear : ¬Covers N F p)
    (A : Board) (U T : Nat → Cell) :
    cost N U T ≤ md n A p + markCost N A F U T := by
  have a := cost_tri N U F T
  have b := cost_tri N F (fun j => A (F j)) T
  rw [cost_sym N U F] at a
  rw [cost_sym N (fun j => A (F j)) T] at b
  have c := short_list ok clear A
  unfold markCost
  omega

theorem start_fee (h : Plan sh dh (hRates N G) N H (G 0).h (fun j => U (N-1-j)))
    (ord : Intervals sh dh N H) :
    cost N U (before N G sh dh) ≤ h.endFee := by
  have u := terminal_fee h ord
  rw [←cost_reindex N U (before N G sh dh)]
  refine Nat.le_trans (Nat.le_of_eq ?_) u
  apply total_change
  intro i hi
  simp only [before,show N-1-(N-1-i)=i by omega]
end Rated

namespace Rated
open SlideCore RatedLine SharedLine.Spot TimedDrain Freight
open SharedLine (Spot total total_mono total_add total_mul total_const total_change total_reverse)
open SlideNet (straight)
open ExactShift (cost)
variable {n N H V t m : Nat} {safe : Cell → Prop}
  {sh sv : Spec} {dh dv r : Dest} {G : Nat → Stage} {extra : Nat → Nat}
  {A B C : Board} {p q : Cell} {F U T Z : Nat → Cell}

def PlanFee {s : Spec} {d : Dest} {S : Rate} {L : Nat} {home : Map}
    (p : Plan s d S N L home T) :=
  allowance N p.periods p.cheap p.W p.stock p.recent p.exc

structure Blueprint (n N H V : Nat) (safe : Cell → Prop)
    (sh : Spec) (dh : Dest) (sv : Spec) (dv : Dest)
    (G : Nat → Stage) (extra r : Dest) (U T : Nat → Cell) where
  times : Schedule n N H V safe sh dh sv dv G extra
  count : 0<N
  spare : N+3≤n*n
  h : Plan sh dh (hRates N G) N H (G 0).h (fun j => U (N-1-j))
  v : Plan sv dv (vRates G) N V (G N).v T
  near : ∀ j, j<N → straight N sh dh sv dv j ≤ dist (U j) (T j) + r j

def Blueprint.billing (t : Blueprint n N H V safe sh dh sv dv G extra r U T) :=
  2992*(PlanFee t.v + 10*total N (cross_v G sv dv) +
       (PlanFee t.h + 10*total N (cross_h N G sh dh)) + total N (fun t => (G t).bend)) + total N extra

def Blueprint.overhead (t : Blueprint n N H V safe sh dh sv dv G extra r U T) :=
  total N r + t.billing + t.h.endFee + t.v.endFee + n*(n*n-N) + n*n + n

theorem appointment (t : Blueprint n N H V safe sh dh sv dv G extra r U T)
    (ok : ExactShift.Good n N F) (clear : ¬Covers N F p)
    (sol : Run n A id p ((G 0).blank 0) m) :
    Run n A id p ((G 0).blank 0)
      (md n A p + 9000000*(markCost N A F U T + t.overhead)) := by
  have good := t.times.mode 0 t.count
  have oh := good.horiz.bounds
  have ov := good.vert.bounds
  obtain ⟨B,walk⟩ := walk_to sol.src sol.dst (dist_cap sol.src sol.dst) A
  obtain ⟨Z,okZ,avoidZ,matchZ,shift⟩ := track walk ok clear
  have run := calendar_run t.times (t.v.book ov) (t.h.book oh) t.count t.spare
    okZ avoidZ (walk.reverse.trans sol)
  have sur : surcharge (t.v.book ov) (t.h.book oh) extra = t.billing := rfl
  rw [sur] at run
  have pre : cost N Z (before N G sh dh) ≤ 2*n + cost N F U + t.h.endFee := by
    have x := cost_tri N Z U (before N G sh dh)
    have y := cost_tri N Z F U
    rw [cost_sym N Z F] at y
    have z := start_fee t.h oh
    omega
  have post : cost N (after N G sv dv) (fun j => B (Z j)) ≤
      t.v.endFee + cost N T (fun j => A (F j)) := by
    have eq : cost N T (fun j => B (Z j)) = cost N T (fun j => A (F j)) := by
      apply total_change
      intro j hj
      dsimp only
      rw [matchZ _ hj]
    have x := cost_tri N (after N G sv dv) T (fun j => B (Z j))
    rw [eq,cost_sym N (after N G sv dv) T] at x
    exact Nat.le_trans x (Nat.add_le_add_right (terminal_fee t.v ov) _)
  have path : total N (straight N sh dh sv dv) ≤ md n A p + markCost N A F U T + total N r := by
    have x := total_mono N t.near
    rw [total_add] at x
    exact Nat.le_trans x (Nat.add_le_add_right (via_refs ok clear A U T) _)
  refine (walk.trans run).weaken ?_
  unfold Blueprint.overhead
  unfold markCost at path ⊢
  have nn := Nat.zero_le (n*n)
  have nn' := Nat.zero_le (n*(n*n-N))
  omega

#print axioms track
#print axioms appointment
end Rated
