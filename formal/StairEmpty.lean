-- SPDX-License-Identifier: MIT
-- 从目标盘逆着空格行程摆出空环。每次加入一个此前不在行程中的格子。
import StairBare
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDStair
set_option maxHeartbeats 1250000
variable {k N r : Nat} {n : Fin k → Nat} {p q : Pos} {A B : Normal N}

def swapInto (A : Normal N) (p : Pos) : Normal N := (scatter A.1 A.2 p,p)

def first (N : Nat) : List Pos → Pos
  | [] => corner N
  | p::_ => p

def roll (N : Nat) : List Pos → Normal N
  | [] => rowGoal N
  | p::l => swapInto (roll N l) p

theorem blank_roll (N : Nat) (l : List Pos) : (roll N l).2=first N l := by
  cases l <;> rfl

theorem into (ok : Filled N A) (fit : InBoard N p) (near : Adj p A.2) :
    RealEdge N A (swapInto A p) := by
  have ne : p≠A.2 := by intro h; rw [h] at near; unfold Adj at near; omega
  exact ⟨ok.1,fit,by change Adj A.2 p; unfold Adj at *; omega,rfl,ok.2 p fit ne⟩

theorem debit (ok : Filled N A) (i : Number N) (hit : A.1 i=p)
    (more : Geo.md (cell N i) A.2=Geo.md (cell N i) p+1) :
    Geo.score N (swapInto A p)=Geo.score N A+1 := by
  let F := Geo.weight (rowGoal N) A
  let G := Geo.weight (rowGoal N) (swapInto A p)
  have rest (j : Number N) (ne : j≠i) : F j=G j := by
    have no : A.1 j≠p := fun e => ne (ok.1.unique _ _ (e.trans hit.symm))
    simp [F,G,swapInto,Geo.weight,scatter,no]
  have e := Belt.transfer F G _ (Geo.clean_labels N) i (Geo.complete_labels _ _) rest
  change Geo.score N A+G i=Geo.score N (swapInto A p)+F i at e
  have d : G i=F i+1 := by
    simp only [G,F,Geo.weight,swapInto,scatter,hit,if_true]
    exact more
  omega

-- 对反向放入的连续一段，最后一个格子的牌暂存在原来的全局空格。
def rest (N : Nat) : List Pos → List Pos
  | [] => []
  | _::l => l++[corner N]

theorem order_roll (N : Nat) (l : List Pos) :
    l++[corner N]=(roll N l).2::rest N l := by
  cases l <;> rfl

structure Rolled (N : Nat) (l : List Pos) : Prop where
  full : Filled N (roll N l)
  track : Track (roll N l) (rest N l) (rowGoal N)
  score : Geo.score N (roll N l)=l.length
  home : ∀ j, cell N j∉l → (roll N l).1 j=cell N j
  away : ∀ j, cell N j∈l → Geo.md (cell N j) ((roll N l).1 j)=1 ∧
    (roll N l).1 j∈corner N::l ∧ ((roll N l).1 j=corner N → cell N j=tail N)

theorem empty_roll (pos : 0<N) : Rolled N [] :=
  ⟨goal_full pos,.nil _,Geo.zero_score _,fun _ _ => rfl,fun _ m => by contradiction⟩

variable {l : List Pos}
theorem Rolled.put (ok : Rolled N l) (slot : Slot N p) (new : p∉l)
    (near : Adj p (first N l)) (endpt : first N l=corner N → p=tail N) :
    Rolled N (p::l) := by
  rw [←blank_roll] at near endpt
  have f := ok.full
  have e := into f slot.1 near
  let i := index slot
  have tgt : cell N i=p := index_ok _
  have hit : (roll N l).1 i=p := (ok.home _ (tgt ▸ new)).trans tgt
  have one : Geo.md p (roll N l).2=1 := by unfold Geo.md; unfold Adj at near; omega
  refine ⟨advance f e,?_,?_,?_,?_⟩
  · change Track _ (l++[corner N]) _
    rw [order_roll]
    exact .cons (edge_rev e) ok.track
  · rw [roll,List.length_cons,←ok.score]
    exact debit f i hit (by rw [tgt,one]; simp [Geo.md])
  · intro j miss
    have off : cell N j∉l := fun m => miss (List.mem_cons_of_mem _ m)
    have neq : cell N j≠p := fun k => miss (List.mem_cons.mpr (.inl k))
    simp [roll,swapInto,scatter,ok.home _ off,neq]
  intro j m
  rcases List.mem_cons.mp m with eq|m
  · have a : (roll N l).1 j=p := (ok.home _ (eq ▸ new)).trans eq
    have b : (roll N l).2∈corner N::p::l := by
      rw [blank_roll]
      cases l <;> simp [first]
    simp only [roll,swapInto,scatter,a,if_true,eq]
    exact ⟨one,b,endpt⟩
  have neq : (roll N l).1 j≠p := by
    intro a
    have ji : j=i := f.1.unique _ _ (a.trans hit.symm)
    rw [ji,tgt] at m
    exact new m
  obtain ⟨d,whereAt,t⟩ := ok.away j m
  simp only [roll,swapInto,scatter,if_neg neq]
  refine ⟨d,?_,t⟩
  rcases List.mem_cons.mp whereAt with a|a <;> simp [a]

theorem rolling (N : Nat) (big : 0<N) (l : List Pos)
    (clean : Distinct (l++[tail N])) (fit : ∀ p, p∈l++[tail N] → Slot N p)
    (edges : ∀ p xs, l++[tail N]=p::xs → Chain p xs (corner N)) :
    Rolled N (l++[tail N]) := by
  induction l with
  | nil =>
    exact (empty_roll big).put (fit _ (List.Mem.head _)) (by simp)
      (edges _ _ rfl) (fun _ => rfl)
  | cons p l ih =>
    have a : Chain p (l++[tail N]) (corner N) := edges p _ rfl
    have ready := ih clean.2 (fun _ m => fit _ (List.mem_cons_of_mem _ m)) (by
      intro x xs h; rw [h] at a; exact a.2)
    refine ready.put (fit _ (List.Mem.head _)) clean.1 ?_ ?_
    · cases l <;> exact a.1
    intro last
    have m : first N (l++[tail N])∈l++[tail N] := by
      cases l <;> exact List.Mem.head _
    exact ((fit _ (List.mem_cons_of_mem _ m)).2 last).elim

namespace Ring
variable (R : Ring n N r)
def base : Normal N := swapInto (roll N R.cells) (corner N)

theorem loop_body : Rolled N R.cells := by
  obtain ⟨l,h⟩ := R.ends
  have f := R.clean
  have t := R.route
  rw [h] at f t ⊢
  apply rolling N (by have := R.big; omega) (head N::l) f.2
  · intro p m
    exact ⟨R.valid _ (h ▸ m),fun e => f.1 (e ▸ m)⟩
  intro p xs eq
  change head N::(l++[tail N])=p::xs at eq
  rw [eq] at t
  exact t.2

theorem at_head : (roll N R.cells).2=head N := by
  obtain ⟨l,h⟩ := R.ends
  rw [h,blank_roll]; rfl

theorem top (R : Ring n N r) : InBoard N (corner N) := by
  have := R.big; unfold InBoard corner; omega

theorem closing : RealEdge N (roll N R.cells) R.base := by
  apply into R.loop_body.full (top R)
  rw [at_head]
  unfold Adj head corner
  omega

theorem last_tile (j : Number N) (hit : (roll N R.cells).1 j=corner N) :
    cell N j=tail N := by
  by_cases m : cell N j∈R.cells
  · exact (R.loop_body.away j m).2.2 hit
  exact ((cell_inside N j).2 ((R.loop_body.home j m).symm.trans hit)).elim

theorem fee : Geo.score N R.base=R.cells.length+1 := by
  obtain ⟨j,hit⟩ := R.closing.2.2.2.2
  change (roll N R.cells).1 j=corner N at hit
  rw [←R.loop_body.score]
  apply debit R.loop_body.full j hit
  rw [at_head,R.last_tile _ hit]
  simp only [Geo.md,tail,head,corner]; omega

theorem stable (j : Number N) (off : cell N j∉R.cells) : R.base.1 j=cell N j := by
  have ne : cell N j≠corner N := (cell_inside N j).2
  simp only [base,swapInto,scatter,R.loop_body.home j off,if_neg ne]

theorem kind (j : Number N) : R.base.1 j=cell N j ∨
    (R.base.1 j=head N ∧ cell N j=tail N) ∨
    (Geo.md (R.base.1 j) (cell N j)=1 ∧ R.base.1 j∈corner N::R.cells) := by
  by_cases m : cell N j∈R.cells
  · simp only [base,swapInto,scatter]
    by_cases a : (roll N R.cells).1 j=corner N
    · rw [if_pos a]
      exact .inr (.inl ⟨R.at_head,R.last_tile j a⟩)
    rw [if_neg a]
    obtain ⟨d,s,_⟩ := R.loop_body.away j m
    exact .inr (.inr ⟨by unfold Geo.md at *; omega,s⟩)
  exact .inl (R.stable j m)

theorem short (j : Number N) : Geo.weight (rowGoal N) R.base j≤2 := by
  change Geo.md (cell N j) (R.base.1 j)≤2
  rcases R.kind j with eq|⟨a,b⟩|⟨d,_⟩
  · rw [eq]; simp [Geo.md]
  · rw [a,b]; unfold Geo.md head tail; omega
  unfold Geo.md at d ⊢
  omega

theorem home_win (i : Fin k) : (R.win i).Fresh R.base := by
  intro j
  apply R.stable
  intro m
  exact R.avoid i _ (by simp [m]) ((R.win i).core j)

theorem guard_win (i : Fin k) : (R.win i).Guard R.base := by
  intro j no p onWay
  by_cases endpt : p=cell N j
  · rw [endpt]; exact no
  have diff : 0<Geo.md p (cell N j) := by
    apply Nat.pos_of_ne_zero
    intro m; apply endpt; unfold Geo.md at m; apply Prod.ext <;> omega
  rcases R.kind j with eq|⟨a,b⟩|⟨d,m⟩
  · rw [eq] at onWay
    simp only [Geo.md] at onWay diff
    omega
  · rw [a,b] at onWay
    rw [b] at endpt
    apply R.avoid i p
    obtain ⟨l,h⟩ := R.ends
    have cases4 : p=corner N ∨ p=diag N ∨ p=head N := by
      simp only [Geo.md,head,tail,corner,diag] at onWay endpt ⊢
      have eta : p=(p.1,p.2) := rfl
      rw [eta] at endpt ⊢
      simp only [Prod.mk.injEq] at endpt ⊢
      omega
    rcases cases4 with e|e|e <;> simp [h,e]
  have same : p=R.base.1 j := by
    rw [d] at onWay
    unfold Geo.md at onWay diff
    apply Prod.ext <;> omega
  apply R.avoid i p
  rw [same]
  rcases List.mem_cons.mp m with e|s <;> simp_all

theorem bare : R.Bare R.base := by
  refine ⟨advance R.loop_body.full R.closing,rfl,R.short,R.fee,?_,R.home_win,R.guard_win⟩
  rw [order_roll]
  exact .cons (edge_rev R.closing) R.loop_body.track
end Ring
end MDStair
#print axioms MDStair.Ring.bare

