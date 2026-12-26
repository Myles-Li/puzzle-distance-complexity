-- 按待填目标移动空格。目标已满一轮时，转到下一未完目标附近的锚点。
import sparse.PlaceBase
namespace LocalPlacement
open SlideCore SlideNet SharedLine SharedGrid Freight

variable {n k N i j : Nat} {g x z labels : Seq} {b p q r : Cell} {A B : Board}

def Live (n k : Nat) (b r p : Cell) := allowed n k b p ∨ p = anchor k r

structure State (n k N : Nat) (b : Cell) (g x : Seq) (r p : Cell) : Prop where
  root : inside n r
  now : Live n k b r p
  old : ∀ i, i < N → Live n k b r (x i)
  empty : ∀ i, i < N → x i ≠ p
  sep : Sep N x
  least : ∀ i, i < N → x i ≠ g i → rowRank n r ≤ rowRank n (g i)

def Holds (N : Nat) (labels x : Seq) (A : Board) :=
  ∀ i, i < N → A (x i) = labels i

def moved (p q : Cell) (x : Seq) : Seq := fun i => exchange p q (x i)

theorem Live.ok (w : Width n k) (ir : inside n r) (l : Live n k b r p) :
    inside n p ∧ free k p := by
  rcases l with h|e
  · exact ⟨h.1,Or.inl h.2.1⟩
  · subst p
    exact ⟨(anchor_ok w ir).1,(anchor_ok w ir).2.1⟩

theorem allowed_ne (w : Width n k) (u : allowed n k b p) (q : Cell) :
    p ≠ anchor k q := by
  intro eq
  have safe := u.2.1
  rw [eq] at safe
  exact refuge_not w _ (by omega) safe

theorem moved_sep (d : Sep N x) (p q : Cell) : Sep N (moved p q x) := by
  intro i j hi hj eq
  have h := congrArg (exchange p q) eq
  simp only [moved,exchange_twice] at h
  exact d i j hi hj h

theorem moved_now (ne : x i ≠ p) : moved p q x i = if x i = q then p else x i := by
  simp [moved,exchange,ne]

theorem moved_clear (ne : x i ≠ p) (pq : p ≠ q) : moved p q x i ≠ q := by
  rw [moved_now ne]
  split <;> assumption

theorem moved_live (l : Live n k b r (x i)) (u : Live n k b r p)
    (ne : x i ≠ p) (q : Cell) : Live n k b r (moved p q x i) := by
  rw [moved_now ne]
  split <;> assumption

theorem moved_holds (w : Width n k) (h : State n k N b g x r p)
    (_u : Live n k b r q) (a : Holds N labels x A)
    (e : Clean (free k) (swap p q A) B) : Holds N labels (moved p q x) B := by
  intro i hi
  have valid := moved_live (h.old i hi) h.now (h.empty i hi) q
  rw [e _ (valid.ok w h.root).2]
  simp only [swap,moved,exchange_twice,a i hi]

def bad (g x : Seq) (N : Nat) := total N (fun i => if x i = g i then 0 else 1)

theorem bad_le : bad g x N ≤ N := by
  refine Nat.le_trans (m := total N (fun _ => 1)) ?_ (by rw [total_unit];omega)
  apply total_mono
  intro i _
  split <;> omega

theorem bad_positive (h : ∃ j, j < N ∧ x j ≠ g j) : 0 < bad g x N := by
  obtain ⟨j,hj,bad⟩ := h
  have u := value_below (F:=fun i => if x i = g i then 0 else 1) j hj
  dsimp only at u
  rw [if_neg bad] at u
  exact u

theorem bad_same (keep : ∀ i, i < N → x i = g i → z i = g i) : bad g z N ≤ bad g x N := by
  apply total_mono
  intro i hi
  by_cases eq : x i = g i
  · rw [if_pos (keep i hi eq)]; omega
  rw [if_neg eq]
  split <;> omega

theorem bad_less (keep : ∀ i, i < N → x i = g i → z i = g i)
    (hj : j < N) (old : x j ≠ g j) (new : z j = g j) : bad g z N + 1 ≤ bad g x N := by
  have one := one_cell N j
  rw [if_pos hj] at one
  unfold bad
  refine Nat.le_trans (m:=bad g z N + total N (fun i => if i=j then 1 else 0)) (by rw [one];exact Nat.le_refl _) ?_
  unfold bad
  rw [← total_add]
  apply total_mono
  intro i hi
  by_cases same : i = j
  · subst i; simp [old,new]
  rw [if_neg same,Nat.add_zero]
  by_cases eq : x i = g i
  · rw [if_pos (keep i hi eq)];omega
  rw [if_neg eq]
  split <;> omega


theorem lift_cost (d : Sep N x) (u : ∀ i, i < N → x i ≠ p) (g : Seq) (q : Cell) :
    travel (moved p q x) g N ≤ travel x g N + dist p q := by
  have a := pick_one d q (dist p q)
  refine Nat.le_trans (m := travel x g N + total N
    (fun i => if x i = q then dist p q else 0)) ?_ (by omega)
  unfold travel
  rw [← total_add]
  apply total_mono
  intro i hi
  rw [moved_now (u i hi)]
  split
  · rename_i eq
    rw [eq]
    have := tri p q (g i)
    omega
  · omega

theorem drop_cost (h : State n k N b g x r (g j)) (hj : j < N) :
    travel (moved (g j) (x j) x) g N + dist (g j) (x j) ≤ travel x g N := by
  let cost := fun i => if i=j then dist (g j) (x j) else 0
  have sum : total N cost = dist (g j) (x j) := by
    have eq : cost = (fun i => dist (g j) (x j) * (if i=j then 1 else 0)) := by
      funext i
      dsimp only [cost]
      split <;> simp
    rw [eq,total_mul,one_cell,if_pos hj,Nat.mul_one]
  refine Nat.le_trans (m := travel (moved (g j) (x j) x) g N + total N cost)
    (by rw [sum]; omega) ?_
  unfold travel
  rw [← total_add]
  apply total_mono
  intro i hi
  rw [moved_now (h.empty i hi)]
  by_cases same : i=j
  · subst i; simp [cost,dist];omega
  have ne : x i ≠ x j := fun e => same (h.sep i j hi hj e)
  simp [cost,ne,same]

def energy (n N : Nat) (g x : Seq) (r : Cell) := travel x g N + (2*(n*n)-rowRank n r)

theorem serve_target (w : Width n k) (h : State n k N b g x r (g j)) (hj : j < N)
    (a : Holds N labels x A) :
    ∃ B z q, Run n A B (g j) q (12000*toll k (g j) q) ∧
      State n k N b g z r q ∧ Holds N labels z B ∧ bad g z N + 1 ≤ bad g x N ∧
      toll k (g j) q + energy n N g z r ≤ energy n N g x r + 9*k := by
  let z := moved (g j) (x j) x
  have p := h.now.ok w h.root
  have q := (h.old j hj).ok w h.root
  obtain ⟨B,run,ok⟩ := jump_here w p.1 q.1 p.2 q.2 A
  have ne := h.empty j hj
  have atj : z j = g j := by rw [show z j = _ from moved_now (q:=x j) ne,if_pos rfl]
  have keep : ∀ i, i < N → x i = g i → z i = g i := by
    intro i hi eq
    by_cases e : x i = x j
    · have same := h.sep i j hi hj e
      subst i; exact atj
    dsimp only [z]
    rw [moved_now (h.empty i hi),if_neg e,eq]
  refine ⟨B,z,x j,run,?_,moved_holds w h (h.old j hj) a ok,
    bad_less keep hj ne atj,?_⟩
  · exact ⟨h.root,h.old j hj,fun i hi => moved_live (h.old i hi) h.now (h.empty i hi) _,
      fun i hi => moved_clear (h.empty i hi) (Ne.symm ne), moved_sep h.sep _ _,
      fun i hi neq => h.least i hi (fun e => neq (keep i hi e))⟩
  · have e := drop_cost h hj
    dsimp only [z,toll,energy]
    omega

end LocalPlacement
