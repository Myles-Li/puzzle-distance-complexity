-- SPDX-License-Identifier: MIT
-- 中段投影。旧方盘上方加 t 行、右方加 t 列，各逻辑子盘与边缘仍有独立保护带。
import PadMiddleBase
import StairWord
namespace MDStair.Window
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
set_option maxHeartbeats 1450000
variable {m n t k r : Nat} {X : Normal m} {A : Normal n} {p : Pos}
  {W : Window m n} {l : List (Number n)} {U V : Normal (n+t)}

def Deep (W : Window m n) (k : Nat) := ∀ p, Old m W.o p →
  ∀ z, Geo.md p z≤2*k → Slot n z

theorem down_inside (h : Old m (MDPad.up t W.o) p) : Old m W.o (MDPad.down t p) := by
  simp only [Old,InBoard,undo,MDPad.up,MDPad.down] at h ⊢; omega

theorem down_core' (h : Core m (MDPad.up t W.o) p) : Core m W.o (MDPad.down t p) :=
  ⟨down_inside h.1,fun eq => h.2 ((up_down t p).symm.trans (congrArg (MDPad.up t) eq))⟩

theorem up_inside' (h : Old m W.o (MDPad.down t p)) : Old m (MDPad.up t W.o) p := by
  simp only [Old,InBoard,undo,MDPad.up,MDPad.down] at h ⊢; omega

def enlarge (W : Window m n) (t : Nat) : Window m (n+t) where
  o := MDPad.up t W.o
  pos := W.pos
  fit p h := by
    have a := up_slot t (W.fit _ (down_inside h))
    rwa [up_down] at a

theorem shifted (W : Window m n) (t : Nat) (p : Pos) :
    place m (MDPad.up t W.o) p=MDPad.up t (place m W.o p) := by
  apply Prod.ext <;> simp only [place,MDPad.up] <;> omega

theorem shift_label (W : Window m n) (t : Nat) (i : Number m) :
    (W.enlarge t).label i=lift t (W.label i) := by
  apply cell_inj _
  rw [dest,cell_lift,dest]
  exact W.shifted t _

theorem transfer (h : W.Copy X A) (a : MDPad.Copy A U) : (W.enlarge t).Copy X U := by
  intro i
  rw [shift_label,a,h]
  exact (W.shifted t _).symm

theorem fit_cell {j : Number (n+t)} (h : Regular n t j) : ∃ i : Number n, lift t i=j := by
  refine ⟨index h,?_⟩
  apply cell_inj _
  rw [cell_lift,index_ok,up_down]

theorem lifted_weight (U : Normal (n+t)) (i : Number n) :
    Geo.weight (rowGoal (n+t)) U (lift t i)=Geo.weight (rowGoal n) (crop n t U) i := by
  simp only [Geo.weight,rowGoal,crop,cell_lift,Geo.md,MDPad.up,MDPad.down]
  omega

theorem buffer (x : Filled m X) (start : W.Set X A) (space : W.Deep k)
    (safe : W.Quiet k l) (p : Here A t k l U) :
    (W.enlarge t).Strip U ∧
      ∀ j, ¬Core m (MDPad.up t W.o) (cell (n+t) j) → ¬Core m (MDPad.up t W.o) (U.1 j) := by
  constructor
  · intro i
    rw [shift_label]
    apply up_inside'
    have off : W.label i∉l := fun m => safe _ m (to_near k (W.core i).1)
    have first : Old m W.o (A.1 (W.label i)) := by
      rw [start.marks]
      exact put_old _ (x.1.labeled _)
    exact in_rect (W:=W) first (W.core i).1 (p.rect _ off)
  intro j ne h
  have a := down_core' (W:=W) h
  by_cases old : Regular n t j
  · obtain ⟨i,rfl⟩ := fit_cell old
    have near : Near k m W.o (cell n i) :=
      ⟨_,a.1,by rw [md_swap]; exact p.old i⟩
    have off : i∉l := fun e => safe i e near
    have bad : ¬Core m W.o (cell n i) := by
      intro b
      apply ne
      rw [cell_lift]
      exact ⟨up_inside' (by rw [down_up]; exact b.1),fun z => b.2 (up_inj z)⟩
    exact start.guard i bad _ (p.rect i off) a
  obtain ⟨z,out,d⟩ := p.alien j old
  exact out (space _ a.1 z d)

theorem shrink_mid (x : Filled m X) (start : W.Set X A) (space : W.Deep k)
    (safe : W.Quiet k l) (p : Walk (Safe A t k l) U r V) :
    (W.enlarge t).PaidRun U V := by
  induction p with
  | root => exact ⟨0,.root,rfl⟩
  | @snoc _ B C _ e ih =>
    have u := buffer x start space safe e.src
    have v := buffer x start space safe e.dst
    obtain ⟨j,hit⟩ := e.edge.2.2.2.2
    by_cases old : Core m (W.enlarge t).o (cell (n+t) j)
    · obtain ⟨i,rfl⟩ : ∃ i, (W.enlarge t).label i=j :=
        ⟨_,(W.enlarge t).tag old⟩
      rw [shift_label] at old hit
      have off : W.label i∉l := fun m => safe _ m (to_near k (W.core i).1)
      have pay := e.hit _ hit off
      rw [←lifted_weight,←lifted_weight] at pay
      obtain ⟨step,cost⟩ := move_old u.1 v.1 e.edge hit old pay
      obtain ⟨d,w,a⟩ := ih
      exact ⟨_,w.snoc step,by omega⟩
    have same := move_external (W:=W.enlarge t) e.edge hit old (u.2 j old) (v.2 j old)
    unfold PaidRun
    rw [←same]
    exact ih

theorem start_blank (x : Filled m X) (b : X.2=corner m)
    (a : W.Copy X A) (ok : Proper n A.1 A.2) : ¬Core m W.o A.2 := by
  intro h
  have place' := undo_slot h
  have old : undo m W.o A.2≠X.2 := by rw [b]; exact place'.2
  obtain ⟨j,e⟩ := x.2 _ place'.1 old
  apply ok.apart (W.label j)
  rw [a,e,cancel_back]

theorem proper_ends (p : Walk (Safe A t k l) U r V) : U=V ∨
    Proper (n+t : Nat) U.1 U.2 ∧ Proper (n+t : Nat) V.1 V.2 := by
  induction p with
  | root => exact .inl rfl
  | snoc _ e ih =>
    refine .inr ⟨?_,(edge_rev e.edge).1⟩
    exact ih.elim (fun a => a.symm ▸ e.edge.1) And.left

theorem project (x : Filled m X) (b : X.2=corner m) (start : W.Set X A)
    (space : W.Deep k) (safe : W.Quiet k l)
    (p : Middle A t k U V l) : Walk (RealEdge m) X (Geo.score m X) (rowGoal m) := by
  have left := transfer start.marks p.first
  have right := transfer (W:=W) (X:=rowGoal m) (A:=rowGoal n) (fun i => W.dest i) p.last
  obtain ⟨r,w⟩ := p.path
  rcases proper_ends w with eq|⟨a,c⟩
  · have solved : X=rowGoal m := by
      refine Prod.ext ?_ b
      funext i
      rw [eq] at left
      exact put_inj _ _ ((left i).symm.trans (right i))
    rw [solved,Geo.zero_score]
    exact .root
  have lft := (W.enlarge t).reduced left b (start_blank x b left a)
  have rgt := (W.enlarge t).reduced right rfl (start_blank (goal_full W.pos) rfl right c)
  obtain ⟨d,q,g⟩ := shrink_mid x start space safe w
  rw [lft,rgt,Geo.zero_score,Nat.zero_add] at g
  rw [lft,rgt,g] at q
  exact q
#print axioms project
end MDStair.Window

