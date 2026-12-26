-- SPDX-License-Identifier: MIT
-- 把全局轨迹裁回一个未付费子盘。外部空格一律折叠到旧角。
import StairBase
import PadLogProof
open ClearRows Parking OptimalSearch Belt.Reversed MDPad
open OptimalSearch.Sliding.Hard (Filled)
namespace MDStair.Window
set_option maxHeartbeats 1500000
variable {n N k s : Nat} {W : Window n N} {X : Normal n}
  {A B C : Normal N} {l r : List (Number N)} {j : Number N}

def Quiet (W : Window n N) (k : Nat) (l : List (Number N)) :=
  ∀ j, j∈l → ¬Near k n W.o (cell N j)

def Strip (W : Window n N) (B : Normal N) := ∀ i, Old n W.o (B.1 (W.label i))

theorem md_swap (x y : Pos) : Geo.md x y=Geo.md y x := by
  unfold Geo.md; omega

theorem in_rect {a b c : Pos} (left : Old n W.o a) (right : Old n W.o c)
    (line : Geo.md a b+Geo.md b c=Geo.md a c) : Old n W.o b := by
  have hx (u v w : Int) : (u-w).natAbs≤(u-v).natAbs+(v-w).natAbs := by omega
  have f := hx a.1 b.1 c.1
  have g := hx a.2 b.2 c.2
  simp only [Old,InBoard,undo,Geo.md] at *
  omega


-- 按牌记录的费用上界。可以由全程增距总数、牌号互异或逐牌计数分别给出。
def Limited (k : Nat) (l : List (Number N)) := ∀ j, count j l≤k

theorem Limited.drop {j : Number N} (h : Limited k (j::l)) : Limited k l := by
  intro i
  have e := h i
  rw [count] at e
  omega

theorem Limited.by_length (h : l.length≤k) : Limited k l := by
  intro j
  apply Nat.le_trans _ h
  clear h
  induction l with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    rw [count,List.length_cons]
    split <;> omega

theorem Limited.once (h : Distinct l) : Limited 1 l := by
  have miss (i : Number N) (t : List (Number N)) (off : i∉t) : count i t=0 := by
    induction t with
    | nil => rfl
    | cons j t ih =>
      have eq : i≠j := fun e => off (List.mem_cons.mpr (.inl e))
      rw [count,if_neg eq,ih (fun m => off (List.mem_cons_of_mem _ m))]
  intro i
  induction l with
  | nil => exact Nat.zero_le _
  | cons j t ih =>
    rw [count]
    by_cases e : i=j
    · subst j; rw [if_pos rfl,miss i t h.1]; exact Nat.le_refl _
    rw [if_neg e,Nat.zero_add]
    exact ih h.2

theorem Limited.bound (h : Limited k l) (p : Log A s B l) (i : Number N) :
    Geo.weight (rowGoal N) B i≤Geo.weight (rowGoal N) A i+k := by
  apply Nat.le_trans _ (Nat.add_le_add_left (h i) _)
  clear h
  induction p with
  | root => exact Nat.le_refl _
  | @good _ _ _ _ j _ e hit down ih =>
    by_cases same : i=j
    · subst i; omega
    rw [Geo.weight,log_still e hit same]
    exact ih
  | @bad _ _ _ _ j _ e hit up ih =>
    rw [count]
    by_cases same : i=j
    · subst i; rw [if_pos rfl]; omega
    rw [Geo.weight,log_still e hit same,if_neg same,Nat.zero_add]
    exact ih

theorem silent (ok : Filled n X) (start : W.Set X A)
    (small : ∀ i, Geo.weight (rowGoal N) A i≤2) (p : Log A s B l)
    (cost : Limited k l) (safe : W.Quiet k l) :
    W.Strip B ∧ ∀ j, ¬Core n W.o (cell N j) → ¬Core n W.o (B.1 j) := by
  have rect (i : Number N) (off : i∉l) :
      Geo.md (A.1 i) (B.1 i)+Geo.md (B.1 i) (cell N i)=Geo.md (A.1 i) (cell N i) := by
    rw [md_swap (B.1 i),md_swap (A.1 i) (cell N i)]
    exact p.rect i off
  constructor
  · intro i
    have t := (W.core i).1
    have off : W.label i∉l := fun m => safe _ m (to_near k t)
    have h : Old n W.o (A.1 (W.label i)) := by
      rw [start.marks i]
      exact put_old W.o (ok.1.labeled i)
    exact in_rect (W:=W) h t (rect _ off)
  intro i ne u
  have a := cost.bound p i
  have b := small i
  have near : Near k n W.o (cell N i) :=
    ⟨_,u.1,by rw [md_swap]; change Geo.weight (rowGoal N) B i≤_; omega⟩
  exact start.guard i ne _ (rect _ (fun m => safe _ m near)) u

theorem move_old (old : W.Strip B) (next : W.Strip C)
    (e : RealEdge N B C) (hit : B.1 j=C.2) (m : Core n W.o (cell N j))
    (drop : Geo.weight (rowGoal N) C j+1=Geo.weight (rowGoal N) B j) :
    RealEdge n (W.shrink B) (W.shrink C) ∧
      Geo.score n (W.shrink C)+1=Geo.score n (W.shrink B) := by
  obtain ⟨i,rfl⟩ : ∃ i, W.label i=j := ⟨_,W.tag m⟩
  have y : Old n W.o C.2 := by rw [←hit]; exact old i
  have x : Old n W.o B.2 := by rw [←log_swap e hit]; exact next i
  have hx : (W.shrink B).2=undo n W.o B.2 := if_pos x
  have hy : (W.shrink C).2=undo n W.o C.2 := if_pos y
  have pick : (W.shrink B).1 i=(W.shrink C).2 := by
    rw [hy]; exact congrArg (undo n W.o) hit
  have step : RealEdge n (W.shrink B) (W.shrink C) := by
    refine ⟨⟨by rw [hx]; exact x,old,?_,?_⟩,by rw [hy]; exact y,
      by rw [hx,hy]; exact undo_adj _ _ e.2.2.1,?_,i,pick⟩
    · intro j eq; rw [hx] at eq
      exact e.1.apart _ (undo_inj n W.o eq)
    · exact fun a b eq => W.unique _ _ (e.1.unique _ _ (undo_inj n W.o eq))
    funext j
    by_cases p : B.1 (W.label j)=C.2
    · simp [shrink,e.2.2.2.1,scatter,p,x,y]
    have d : undo n W.o (B.1 (W.label j))≠undo n W.o C.2 := mt (undo_inj n W.o) p
    simp [shrink,e.2.2.2.1,scatter,p,x,y,d]
  have weight (Y : Normal N) :
      Geo.weight (rowGoal n) (W.shrink Y) i=Geo.weight (rowGoal N) Y (W.label i) := by
    simp only [Geo.weight,rowGoal,shrink,dest]
    rw [←dist_undo n W.o (place _ _ _) _,cancel]
  have total := log_transfer step pick
  rw [weight,weight] at total
  exact ⟨step,by omega⟩

theorem move_external (e : RealEdge N B C) (hit : B.1 j=C.2)
    (out : ¬Core n W.o (cell N j))
    (a : ¬Core n W.o (B.1 j)) (b : ¬Core n W.o (C.1 j)) :
    W.shrink B=W.shrink C := by
  rw [hit] at a
  rw [log_swap e hit] at b
  refine Prod.ext ?_ ((W.away _ b).trans (W.away _ a).symm)
  funext i
  have ne : W.label i≠j := by intro h; apply out; rw [←h]; exact W.core i
  exact congrArg (undo n W.o) (log_still e hit ne).symm

def PaidRun (W : Window n N) (A B : Normal N) :=
  ∃ d, Walk (RealEdge n) (W.shrink A) d (W.shrink B) ∧
    Geo.score n (W.shrink B)+d=Geo.score n (W.shrink A)

theorem shrink_run (ok : Filled n X) (start : W.Set X A)
    (small : ∀ i, Geo.weight (rowGoal N) A i≤2) (p : Log A s B l)
    (cost : Limited k l) (safe : W.Quiet k l) : W.PaidRun A B := by
  induction p with
  | root => exact ⟨0,.root,rfl⟩
  | @good h Y Z ys i q e hit dec ih =>
    have a := silent ok start small q cost safe
    have b := silent ok start small (q.good e hit dec) cost safe
    by_cases m : Core n W.o (cell N i)
    · obtain ⟨r,w,h'⟩ := ih cost safe
      obtain ⟨step,paid⟩ := move_old a.1 b.1 e hit m dec
      exact ⟨_,w.snoc step,by omega⟩
    have same := move_external e hit m (a.2 i m) (b.2 i m)
    unfold PaidRun
    rw [←same]
    exact ih cost safe
  | @bad h Y Z ys i q e hit inc ih =>
    have pay : Limited k ys := cost.drop
    have keep : W.Quiet k ys := fun j z => safe _ (List.mem_cons_of_mem _ z)
    have a := silent ok start small q pay keep
    have b := silent ok start small (q.bad e hit inc) cost safe
    have m : ¬Core n W.o (cell N i) := fun f => safe i (List.Mem.head _) (to_near _ f.1)
    have same := move_external e hit m (a.2 i m) (b.2 i m)
    unfold PaidRun
    rw [←same]
    exact ih pay keep

theorem recover_limited (ok : Filled n X) (x : X.2=corner n) (start : W.Set X A)
    (small : ∀ i, Geo.weight (rowGoal N) A i≤2) (p : Log A s (rowGoal N) l)
    (cost : Limited k l) (safe : W.Quiet k l) :
    Walk (RealEdge n) X (Geo.score n X) (rowGoal n) := by
  obtain ⟨d,w,h⟩ := shrink_run ok start small p cost safe
  rw [W.final,W.reduced start.marks x start.blank,Geo.zero_score,Nat.zero_add] at h
  rw [W.final,W.reduced start.marks x start.blank,h] at w
  exact w

theorem recover (ok : Filled n X) (x : X.2=corner n) (start : W.Set X A)
    (small : ∀ i, Geo.weight (rowGoal N) A i≤2) (p : Log A s (rowGoal N) l)
    (cost : l.length≤k) (safe : W.Quiet k l) :
    Walk (RealEdge n) X (Geo.score n X) (rowGoal n) := by
  exact recover_limited ok x start small p (Limited.by_length cost) safe

#print axioms silent
#print axioms shrink_run
#print axioms recover
end MDStair.Window

