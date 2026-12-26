/-
  SPDX-License-Identifier: MIT
  多轮中央清道。棋盘按 (行,列) 编号。每个跟踪块的初、末坐标由函数记录。
  路线逐步交换空格，分别输出每个跟踪块的费用和总步数。横步必须避开所有跟踪块。
  有效初始盘的标签位置互异、空格为空。这两个条件只需在把轨迹解释为实盘时使用。
-/
import Init

namespace ClearRows
set_option maxHeartbeats 1500000

abbrev P := Int × Int
abbrev Board (T : Type) := T → P
def InBoard (n : Int) (p : P) := 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n
def Adj (p q : P) := (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
                         (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

variable {T : Type}
abbrev Cost (T : Type) := T → Nat
def zero : Cost T := fun _ => 0
def plus (f g : Cost T) : Cost T := fun i => f i + g i

def scatter (s : Board T) (blank dst : P) : Board T :=
  fun i => if s i = dst then blank else s i
def toll (s : Board T) (dst : P) : Cost T := fun i => if s i = dst then 1 else 0

inductive Trace (n : Int) :
    Board T → P → Board T → P → Cost T → Nat → Prop
  | stay (s : Board T) (z : P) : Trace n s z s z zero 0
  | move {s : Board T} {z w : P} (valid : InBoard n w) (adj : Adj z w)
      (verticalPaid : z.1 = w.1 → ∀ i, s i ≠ w) :
      Trace n s z (scatter s z w) w (toll s w) 1
  | join {s t u : Board T} {z x y : P} {f g : Cost T} {a b : Nat}
      (first : Trace n s z t x f a) (second : Trace n t x u y g b) :
      Trace n s z u y (plus f g) (a+b)

variable {n : Int} {s t u : Board T} {z w y : P} {f : Cost T} {a b : Nat}
theorem free_step (valid : InBoard n w) (adj : Adj z w) (empty : ∀ i, s i ≠ w) :
    Trace n s z s w zero 1 := by
  have d : scatter s z w = s := by funext i; simp [scatter, empty i]
  have fee : toll s w = zero := by funext i; simp [toll, zero, empty i]
  have h := Trace.move (s := s) valid adj (fun _ => empty)
  rw [d, fee] at h
  exact h

theorem free_before (l : Trace n s z s w zero a) (r : Trace n s w t y f b) :
    Trace n s z t y f (a+b) := by
  have h := l.join r
  rw [show plus zero f = f by funext i; simp [plus,zero]] at h
  exact h

theorem free_after (l : Trace n s z t w f a) (r : Trace n t w t y zero b) :
    Trace n s z t y f (a+b) := by
  have h := l.join r
  rw [show plus f zero = f by funext i; simp [plus,zero]] at h
  exact h

def between (x y u : Int) := (x ≤ u ∧ u ≤ y) ∨ (y ≤ u ∧ u ≤ x)
def Allow (n : Int) (s : Board T) (z : P) := InBoard n z ∧ ∀ i, s i ≠ z

-- 可以正、反两个方向走过空白行或列。将区间长度作为递减的归纳量。
theorem free_interval (p : Int → P)
    (link : ∀ i j, i+1=j ∨ j+1=i → Adj (p i) (p j))
    (k : Nat) (x y : Int) (span : y-x ≤ k ∧ x-y ≤ k)
    (empty : ∀ j, between x y j → Allow n s (p j)) :
    ∃ d, d ≤ k ∧ Trace n s (p x) s (p y) zero d := by
  induction k generalizing x with
  | zero =>
    have : x=y := by omega
    subst x
    exact ⟨0, Nat.le_refl _, .stay _ _⟩
  | succ k ih =>
    by_cases eq : x=y
    · subst x
      exact ⟨0, Nat.zero_le _, .stay _ _⟩
    let j : Int := if x<y then x+1 else x-1
    have jclose : x+1=j ∨ j+1=x := by simp only [j]; split <;> omega
    have jbetween : between x y j := by unfold between; simp only [j]; split <;> omega
    have js := empty j jbetween
    have first := free_step js.1 (link _ _ jclose) js.2
    obtain ⟨d, le, rest⟩ := ih j (by simp only [j]; split <;> omega)
      (fun v h => empty v (by unfold between at *; omega))
    exact ⟨1+d, by omega, free_before first rest⟩

theorem free_row (r x y : Int) (range : y-x ≤ n ∧ x-y ≤ n)
    (empty : ∀ c, between x y c → Allow n s (r,c)) :
    ∃ d : Nat, (d:Int) ≤ n ∧ Trace n s (r,x) s (r,y) zero d := by
  have ne := Int.toNat_of_nonneg (a:=n) (by omega)
  obtain ⟨d, le, path⟩ := free_interval (n:=n) (s:=s) (fun c => (r,c))
      (fun _ _ e => Or.inl ⟨rfl,e⟩) n.toNat x y (by omega) empty
  exact ⟨d, by omega, path⟩

theorem free_col (c x y : Int) (range : y-x ≤ n ∧ x-y ≤ n)
    (empty : ∀ r, between x y r → Allow n s (r,c)) :
    ∃ d : Nat, (d:Int) ≤ n ∧ Trace n s (x,c) s (y,c) zero d := by
  have ne := Int.toNat_of_nonneg (a:=n) (by omega)
  obtain ⟨d, le, path⟩ := free_interval (n:=n) (s:=s) (fun r => (r,c))
      (fun _ _ e => Or.inr ⟨rfl,e⟩) n.toNat x y (by omega) empty
  exact ⟨d, by omega, path⟩

-- 空格从第 lo 行沿 c 列走到 hi 行。每个命中的跟踪块上移一步。
def shift (lo hi c : Int) (s : Board T) : Board T := fun i =>
  if (s i).2 = c ∧ lo < (s i).1 ∧ (s i).1 ≤ hi then ((s i).1-1,c) else s i
def bill (lo hi c : Int) (s : Board T) : Cost T := fun i =>
  if (s i).2 = c ∧ lo < (s i).1 ∧ (s i).1 ≤ hi then 1 else 0

theorem shift_step (lo hi c : Int) (order : lo ≤ hi) :
    scatter (shift lo hi c s) (hi,c) (hi+1,c) = shift lo (hi+1) c s ∧
    plus (bill lo hi c s) (toll (shift lo hi c s) (hi+1,c)) = bill lo (hi+1) c s := by
  constructor <;> funext i <;> cases pos : s i with
  | mk r j =>
    simp only [scatter, shift, plus, toll, bill, pos]
    by_cases col : j=c
    · subst j
      by_cases h : lo < r ∧ r ≤ hi
      · have ne : r-1 ≠ hi+1 := by omega
        simp [h, show lo<r from h.1, show r≤hi from h.2, show r≤hi+1 from by omega, ne]
      · by_cases last : r=hi+1
        · subst r; simp [show lo<hi+1 by omega, show ¬hi+1≤hi by omega]
        · have h' : ¬ (lo < r ∧ r ≤ hi+1) := by omega
          simp [h,h',last]
    · simp [col]

theorem down (lo c : Int) (k : Nat) (valid : 1 ≤ lo ∧ lo+k ≤ n ∧ 1 ≤ c ∧ c ≤ n) :
    Trace n s (lo,c) (shift lo (lo+k) c s) (lo+k,c) (bill lo (lo+k) c s) k := by
  induction k with
  | zero =>
    have hs : shift lo lo c s = s := by
      funext i; unfold shift; split <;> first | omega | rfl
    have hb : bill lo lo c s = zero := by
      funext i; unfold bill zero; split <;> omega
    simp only [Int.ofNat_zero, Int.add_zero, hs, hb]
    exact .stay _ _
  | succ k ih =>
    have prev := ih (by omega)
    have step := Trace.move (n:=n) (s:=shift lo (lo+k) c s) (z:=(lo+k,c)) (w:=(lo+k+1,c))
       (by unfold InBoard; dsimp; omega) (Or.inr ⟨rfl,Or.inl rfl⟩)
       (by intro h; dsimp at h; omega)
    have all := prev.join step
    have pair := shift_step (s:=s) lo (lo+k) c (by omega)
    rw [pair.1,pair.2] at all
    rw [show lo+(k.succ:Int)=lo+k+1 by omega]
    exact all

#print axioms down

-- 对固定一列，先经空行和通道到上端，逐步下行，再用已清空的行段返回。
def ValidBox (n q lo hi : Int) : Prop :=
  1 ≤ q ∧ q ≤ n ∧ 2 ≤ lo ∧ lo < hi ∧ hi ≤ n

structure OpenFor (s : Board T) (q lo hi : Int) (cols : List Int) : Prop where
  lane : ∀ i, (s i).2 ≠ q
  above : ∀ i, (s i).1 ≠ lo-1
  entry : ∀ c, c ∈ cols → ∀ i, s i ≠ (lo,c)
  bottom : ∀ c, c ∈ cols → ∀ i,
    (s i).1 = hi → between q c (s i).2 → (s i).2 ∈ cols

inductive Outward (n q : Int) : List Int → Prop
  | nil : Outward n q []
  | cons {c : Int} {cs : List Int} (bound : 1 ≤ c ∧ c ≤ n ∧ c ≠ q)
      (order : ∀ x, x ∈ cs → ¬ between q c x)
      (rest : Outward n q cs) : Outward n q (c::cs)

variable {lo hi q c : Int} {cs : List Int}

theorem shifted_bottom (valid : ValidBox n q lo hi) (i : T)
    (bottom : (shift lo hi c s i).1 = hi) :
    (s i).1=hi ∧ (s i).2≠c ∧ shift lo hi c s i=s i := by
  unfold ValidBox at valid
  unfold shift at *
  split at bottom
  · simp only at bottom
    omega
  · split <;> first | contradiction | exact ⟨bottom,by omega,rfl⟩

theorem shifted_column (i : T) : (shift lo hi c s i).2 = (s i).2 := by
  unfold shift
  split <;> first | rfl | symm; assumption | simp_all

theorem open_after (valid : ValidBox n q lo hi)
    (order : ∀ x, x ∈ cs → ¬ between q c x)
    (openStart : OpenFor s q lo hi (c::cs)) :
    OpenFor (shift lo hi c s) q lo hi cs := by
  constructor
  · intro i
    rw [shifted_column]
    exact openStart.lane i
  · intro i
    have h := openStart.above i
    unfold shift
    split
    · simp only; omega
    · exact h
  · intro j hj i
    have ne : j ≠ c := by
      intro e
      exact order j hj (by unfold between; omega)
    have h := openStart.entry j (List.mem_cons_of_mem _ hj) i
    unfold shift
    split
    · simp only [ne_eq, Prod.mk.injEq]; omega
    · exact h
  · intro j hj i hb mid
    obtain ⟨old,ne,eq⟩ := shifted_bottom valid i hb
    rw [eq] at mid ⊢
    have hc := openStart.bottom j (List.mem_cons_of_mem _ hj) i old mid
    exact (List.mem_cons.mp hc).resolve_left ne

theorem one_column (valid : ValidBox n q lo hi)
    (bound : 1 ≤ c ∧ c ≤ n ∧ c ≠ q)
    (order : ∀ x, x ∈ cs → ¬ between q c x)
    (openStart : OpenFor s q lo hi (c::cs)) :
    ∃ d : Nat, (d:Int) ≤ 5*n ∧
      Trace n s (lo-1,q) (shift lo hi c s) (lo-1,q) (bill lo hi c s) d := by
  have dims := valid
  unfold ValidBox at dims
  obtain ⟨d1,h1,p1⟩ := free_row (s:=s) (n:=n) (lo-1) q c (by omega) (by
    intro j h
    unfold between at h
    exact ⟨by unfold InBoard; dsimp; omega, fun i e =>
      openStart.above i (congrArg Prod.fst e)⟩)
  have p2 : Trace n s (lo-1,c) s (lo,c) zero 1 :=
    free_step (by unfold InBoard; dsimp; omega)
      (Or.inr ⟨rfl,Or.inl (by simp)⟩) (openStart.entry c (by simp))
  have eq := Int.toNat_of_nonneg (a:=hi-lo) (by omega)
  have p3 := down (n:=n) (s:=s) lo c (hi-lo).toNat (by omega)
  rw [show lo+((hi-lo).toNat:Int)=hi from by omega] at p3
  obtain ⟨d4,h4,p4⟩ := free_row (s:=shift lo hi c s) (n:=n) hi c q (by omega) (by
    intro j h
    unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro i e
    obtain ⟨old,ne,eqr⟩ := shifted_bottom valid i (congrArg Prod.fst e)
    rw [eqr] at e
    have col : (s i).2=j := congrArg Prod.snd e
    have range : between q c (s i).2 := by unfold between; omega
    have mem := openStart.bottom c (by simp) i old range
    exact order _ ((List.mem_cons.mp mem).resolve_left ne) range)
  obtain ⟨d5,h5,p5⟩ := free_col (s:=shift lo hi c s) (n:=n) q hi (lo-1) (by omega) (by
    intro j h
    unfold between at h
    refine ⟨by unfold InBoard; dsimp; omega, ?_⟩
    intro i e
    have col : (shift lo hi c s i).2=q := congrArg Prod.snd e
    rw [shifted_column] at col
    exact openStart.lane i col)
  have whole := free_after (free_after (free_before p1 (free_before p2 p3)) p4) p5
  exact ⟨_,by omega,whole⟩

#print axioms one_column

def shiftCols (lo hi : Int) (cs : List Int) (s : Board T) : Board T := fun i =>
  if (s i).2 ∈ cs ∧ lo < (s i).1 ∧ (s i).1 ≤ hi then ((s i).1-1,(s i).2) else s i
def billCols (lo hi : Int) (cs : List Int) (s : Board T) : Cost T := fun i =>
  if (s i).2 ∈ cs ∧ lo < (s i).1 ∧ (s i).1 ≤ hi then 1 else 0

theorem cols_step (diff : c ∉ cs) :
    shiftCols lo hi cs (shift lo hi c s) = shiftCols lo hi (c::cs) s ∧
    plus (bill lo hi c s) (billCols lo hi cs (shift lo hi c s)) =
    billCols lo hi (c::cs) s := by
  constructor <;> funext i <;> cases pos : s i with
  | mk r j =>
    by_cases eq : j=c
    · subst j
      by_cases h : lo < r ∧ r ≤ hi
      · simp [shift,shiftCols,bill,billCols,plus,pos,h.1,h.2,diff]
      · simp [shift,shiftCols,bill,billCols,plus,pos,h,diff]
    · simp [shift,shiftCols,bill,billCols,plus,pos,eq]

theorem clear_columns (valid : ValidBox n q lo hi)
    (ordered : Outward n q cs)
    (openStart : OpenFor s q lo hi cs) :
    ∃ d : Nat, (d:Int) ≤ 5*n*(cs.length:Int) ∧
      Trace n s (lo-1,q) (shiftCols lo hi cs s) (lo-1,q) (billCols lo hi cs s) d := by
  induction ordered generalizing s with
  | nil =>
    have fs : shiftCols lo hi [] s = s := by funext i; simp [shiftCols]
    have fb : billCols lo hi [] s = zero := by funext i; simp [billCols,zero]
    rw [fs,fb]
    exact ⟨0,by simp,.stay _ _⟩
  | @cons c cs bound order _ ih =>
    obtain ⟨d,h,p⟩ := one_column valid bound order openStart
    obtain ⟨e,k,r⟩ := ih (open_after valid order openStart)
    have all := p.join r
    have pair := cols_step (lo:=lo) (hi:=hi) (s:=s) (c:=c) (cs:=cs) (by
      intro mem
      exact order c mem (by unfold between; omega))
    rw [pair.1,pair.2] at all
    refine ⟨d+e, ?_, all⟩
    simp only [List.length_cons, Int.ofNat_succ,Int.mul_add,Int.mul_one]
    omega

-- 任意有限待处理列集，都可插入成从通道向两边逐渐远离的无重复次序。
-- 用距 q 的绝对距离排序，同距的左右两列互不妨碍。
def delta (q c : Int) : Int := if c ≤ q then q-c else c-q

def addCol (q c : Int) : List Int → List Int
  | [] => [c]
  | x::xs =>
    if x=c then x::xs
    else if delta q c < delta q x then c::x::xs
    else x :: addCol q c xs

theorem mem_addCol (q c x : Int) (cs : List Int) :
    x ∈ addCol q c cs ↔ x=c ∨ x∈cs := by
  induction cs with
  | nil => simp [addCol]
  | cons a tail ih =>
    rw [addCol]
    split
    · subst a; simp
    · split
      · exact List.mem_cons
      · rw [List.mem_cons, ih, List.mem_cons]
        constructor
        · rintro (h|h|h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h|h|h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

inductive ByDistance (n q : Int) : List Int → Prop
  | nil : ByDistance n q []
  | cons {c : Int} {cs : List Int} (bound : 1 ≤ c ∧ c ≤ n ∧ c ≠ q)
      (order : ∀ x, x ∈ cs → c ≠ x ∧ delta q c ≤ delta q x)
      (rest : ByDistance n q cs) : ByDistance n q (c::cs)

theorem distance_out (h : ByDistance n q cs) : Outward n q cs := by
  induction h with
  | nil => exact .nil
  | @cons c cs bound order _ ih =>
    refine .cons bound ?_ ih
    intro x mem mid
    obtain ⟨ne,le⟩ := order x mem
    unfold between at mid
    unfold delta at le
    split at le <;> split at le <;> omega

theorem sorted_addCol (h : ByDistance n q cs)
    (bound : 1 ≤ c ∧ c ≤ n ∧ c ≠ q) :
    ByDistance n q (addCol q c cs) := by
  induction h with
  | nil =>
    exact .cons bound (by simp) .nil
  | @cons x xs hx ord tail ih =>
    rw [addCol]
    split
    · exact .cons hx ord tail
    · rename_i ne
      split
      · rename_i le
        refine .cons bound ?_ (.cons hx ord tail)
        intro y mem
        rcases List.mem_cons.mp mem with eq|rest
        · subst y; exact ⟨Ne.symm ne,by omega⟩
        · have pair := ord y rest
          exact ⟨by intro e; subst y; omega,by omega⟩
      · rename_i lt
        refine .cons hx ?_ ih
        intro y mem
        rcases (mem_addCol _ _ _ _).mp mem with eq|rest
        · subst y; exact ⟨ne,by omega⟩
        · exact ord y rest

#print axioms clear_columns
#print axioms sorted_addCol

def sortCols (q : Int) : List Int → List Int
  | [] => []
  | x::xs => addCol q x (sortCols q xs)

theorem sortedCols (bound : ∀ x, x ∈ cs → 1 ≤ x ∧ x ≤ n ∧ x ≠ q) :
    ByDistance n q (sortCols q cs) := by
  induction cs with
  | nil => exact .nil
  | cons x xs ih =>
    exact sorted_addCol (ih (fun a h => bound a (List.mem_cons_of_mem _ h))) (bound x (by simp))

theorem mem_sortedCols (x q : Int) (cs : List Int) :
    x ∈ sortCols q cs ↔ x∈cs := by
  induction cs with
  | nil => simp [sortCols]
  | cons c cs ih =>
    rw [sortCols,mem_addCol,ih,List.mem_cons]

theorem add_length (c q : Int) (cs : List Int) : (addCol q c cs).length ≤ cs.length+1 := by
  induction cs with
  | nil => simp [addCol]
  | cons x xs ih =>
    rw [addCol]
    split
    · omega
    · split <;> simp only [List.length_cons] <;> omega

theorem sorted_length (q : Int) (cs : List Int) : (sortCols q cs).length ≤ cs.length := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [sortCols,List.length_cons]
    have := add_length x q (sortCols q xs)
    omega

def raised (lo hi : Int) (k : Nat) (s : Board T) : Board T := fun i =>
  if lo < (s i).1 ∧ (s i).1 ≤ hi then ((s i).1-k,(s i).2) else s i
def cost (lo hi : Int) (k : Nat) (s : Board T) : Cost T := fun i =>
  if lo < (s i).1 ∧ (s i).1 ≤ hi then k else 0

-- 参数 cs 可有重复，至多列举一次每个跟踪块，目的只是覆盖全部受影响列。
theorem one_round (valid : ValidBox n q lo hi)
    (bound : ∀ x, x ∈ cs → 1 ≤ x ∧ x ≤ n ∧ x ≠ q)
    (cover : ∀ i, (s i).2∈cs)
    (empty : ∀ i, (s i).1≠lo ∧ (s i).1≠lo-1) :
    ∃ d : Nat, (d:Int) ≤ 5*n*(cs.length:Int) ∧
      Trace n s (lo-1,q) (raised lo hi 1 s) (lo-1,q) (cost lo hi 1 s) d := by
  have order := distance_out (sortedCols bound)
  have mem (i : T) := (mem_sortedCols _ q cs).mpr (cover i)
  have opens : OpenFor s q lo hi (sortCols q cs) := by
    refine ⟨fun i => (bound _ (cover i)).2.2, fun i => (empty i).2, ?_, ?_⟩
    · intro _ _ i e
      exact (empty i).1 (congrArg Prod.fst e)
    · exact fun _ _ i _ _ => mem i
  obtain ⟨d,le,path⟩ := clear_columns valid order opens
  have hs : shiftCols lo hi (sortCols q cs) s = raised lo hi 1 s := by
    funext i; simp [shiftCols,raised,mem i]
  have hb : billCols lo hi (sortCols q cs) s = cost lo hi 1 s := by
    funext i; simp [billCols,cost,mem i]
  rw [hs,hb] at path
  have len := sorted_length q cs
  have nonneg : 0 ≤ 5*n := by unfold ValidBox at valid; omega
  have mono := Int.mul_le_mul_of_nonneg_left
      (show ((sortCols q cs).length:Int) ≤ (cs.length:Int) by omega) nonneg
  exact ⟨d,Int.le_trans le mono,path⟩

theorem raised_column (i : T) (k : Nat) : (raised lo hi k s i).2 = (s i).2 := by
  unfold raised
  split <;> rfl

theorem raises_add {k : Nat}
    (gap : ∀ i, (s i).1 < lo-k ∨ lo < (s i).1) :
    raised (lo-k) hi 1 (raised lo hi k s) = raised lo hi (k+1) s ∧
    plus (cost lo hi k s) (cost (lo-k) hi 1 (raised lo hi k s)) = cost lo hi (k+1) s := by
  constructor <;> funext i <;> have h := gap i
  all_goals by_cases inside : lo < (s i).1 ∧ (s i).1 ≤ hi
  all_goals first
    | (have val : lo-k < (s i).1-k ∧ (s i).1-k ≤ hi := by omega
       simp [raised,cost,plus,inside,val.1,val.2]
       try omega)
    | (have val : ¬ (lo-k < (s i).1 ∧ (s i).1 ≤ hi) := by omega
       simp [raised,cost,plus,inside,val])

-- 初始上方 k+1 行空，k 轮后最底 k 行空。
theorem clear_rect (k : Nat)
    (valid : 1 ≤ q ∧ q ≤ n ∧ 2+k ≤ lo ∧ lo < hi ∧ hi ≤ n)
    (bound : ∀ x, x ∈ cs → 1 ≤ x ∧ x ≤ n ∧ x ≠ q)
    (cover : ∀ i, (s i).2∈cs)
    (gap : ∀ i, (s i).1 < lo-k ∨ lo < (s i).1) :
    ∃ d : Nat, (d:Int) ≤ k*(5*n*(cs.length:Int)+1) ∧
      Trace n s (lo-1,q) (raised lo hi k s) (lo-1-k,q) (cost lo hi k s) d := by
  induction k with
  | zero =>
    have hs : raised lo hi 0 s = s := by funext i; simp [raised]
    have hb : cost lo hi 0 s = zero := by funext i; simp [cost,zero]
    rw [hs,hb]
    simp only [Int.ofNat_zero, Int.zero_mul, Int.sub_zero]
    exact ⟨0,by simp,.stay _ _⟩
  | succ k ih =>
    have gap' : ∀ i, (s i).1 < lo-k ∨ lo < (s i).1 := by
      intro i; have := gap i; omega
    obtain ⟨d,le,path⟩ := ih (by omega) gap'
    have box : ValidBox n q (lo-k) hi := by unfold ValidBox; omega
    have old (i : T) : (raised lo hi k s i).2 ∈ cs := by rw [raised_column]; exact cover i
    have space : ∀ i, (raised lo hi k s i).1 ≠ lo-k ∧ (raised lo hi k s i).1 ≠ lo-k-1 := by
      intro i; have := gap i
      unfold raised
      split <;> dsimp <;> omega
    obtain ⟨e,le',next⟩ := one_round box bound old space
    rw [show lo-1-k=lo-k-1 by omega] at path
    have both := path.join next
    have pair := raises_add (hi:=hi) gap'
    rw [pair.1,pair.2] at both
    have lift : Trace n (raised lo hi k.succ s) (lo-k-1,q)
            (raised lo hi k.succ s) (lo-1-k.succ,q) zero 1 := by
      refine free_step (by unfold InBoard; dsimp; omega)
        (Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩) ?_
      intro i eq
      have col : (raised lo hi k.succ s i).2=q := congrArg Prod.snd eq
      rw [raised_column] at col
      exact (bound _ (cover i)).2.2 col
    have whole := free_after both lift
    refine ⟨_,?_,whole⟩
    rw [Int.ofNat_succ k,Int.add_mul (k:Int) 1,Int.one_mul]
    omega

#print axioms one_round
#print axioms clear_rect

structure Proper (n : Int) (s : Board T) (z : P) : Prop where
  blank : InBoard n z
  labeled : ∀ i, InBoard n (s i)
  apart : ∀ i, s i ≠ z
  unique : ∀ i j, s i = s j → i=j

-- 从有效初盘出发，每个子路径都保持盘面合法，全部跟踪块的列号固定不变。
theorem safety (run : Trace n s z t w f a) (ok : Proper n s z) :
    Proper n t w ∧ ∀ i, (t i).2 = (s i).2 := by
  induction run with
  | stay => exact ⟨ok,fun _ => rfl⟩
  | @move s z w valid adj vert =>
    have ne : z ≠ w := by
      intro eq; subst w; unfold Adj at adj; omega
    refine ⟨⟨valid,?_,?_,?_⟩,?_⟩
    · intro i
      unfold scatter; split
      · exact ok.blank
      · exact ok.labeled i
    · intro i
      unfold scatter; split <;> assumption
    · intro i j e
      apply ok.unique
      unfold scatter at e
      split at e <;> split at e
      · rename_i h k; exact h.trans k.symm
      · exact (ok.apart j e.symm).elim
      · exact (ok.apart i e).elim
      · exact e
    · intro i
      unfold scatter; split
      · rename_i eq
        rw [eq]
        exact adj.elim (fun h => (vert h.1 i eq).elim) (fun h => h.1)
      · rfl
  | join _ _ ih jh =>
    obtain ⟨mid,first⟩ := ih ok
    obtain ⟨last,second⟩ := jh mid
    exact ⟨last,fun i => (second i).trans (first i)⟩

-- 结论把逐步轨迹、步数、费用、空出的整行及未跟踪的通道一起导出。
theorem clear_band (k : Nat)
    (valid : 1 ≤ q ∧ q ≤ n ∧ 2+k ≤ lo ∧ lo < hi ∧ hi ≤ n)
    (bound : ∀ x, x ∈ cs → 1 ≤ x ∧ x ≤ n ∧ x ≠ q)
    (cover : ∀ i, (s i).2∈cs)
    (gap : ∀ i, (s i).1 < lo-k ∨ lo < (s i).1)
    (ok : Proper n s (lo-1,q)) :
    ∃ d : Nat, (d:Int) ≤ k*(5*n*(cs.length:Int)+1) ∧
      Trace n s (lo-1,q) (raised lo hi k s) (lo-1-k,q) (cost lo hi k s) d ∧
      Proper n (raised lo hi k s) (lo-1-k,q) ∧
      ∀ i, (raised lo hi k s i).2 = (s i).2 ∧
           (raised lo hi k s i).2 ≠ q ∧
           ((raised lo hi k s i).1 ≤ hi-k ∨ hi < (raised lo hi k s i).1) ∧
           cost lo hi k s i ≤ k := by
  obtain ⟨d,h,path⟩ := clear_rect k valid bound cover gap
  obtain ⟨last,cols⟩ := safety path ok
  refine ⟨d,h,path,last,?_⟩
  intro i
  refine ⟨cols i,?_,?_,?_⟩
  · rw [cols]
    exact (bound _ (cover i)).2.2
  · have h' := gap i
    unfold raised; split <;> (try dsimp) <;> omega
  · unfold cost; split <;> omega

#print axioms safety
#print axioms clear_band

-- 用一条有限禁用清单选择空位，不要求清单无重复。
theorem remove_once {x : Int} (hit : x ∈ cs) :
    ∃ rest : List Int, rest.length+1=cs.length ∧
      ∀ y, y ∈ cs → y ≠ x → y ∈ rest := by
  induction cs with
  | nil => simp at hit
  | cons a as ih =>
    rcases List.mem_cons.mp hit with same|tail
    · subst a
      exact ⟨as,rfl,fun _ h ne => (List.mem_cons.mp h).resolve_left ne⟩
    · obtain ⟨rs,len,sub⟩ := ih tail
      refine ⟨a::rs,by simp [len],?_⟩
      intro y h ne
      rw [List.mem_cons] at h ⊢
      exact Or.imp_right (fun m => sub _ m ne) h

theorem hole (k : Nat) (ban : List Int) (left right : Int)
    (room : ban.length ≤ k ∧ (k:Int) ≤ right-left) :
    ∃ j, left ≤ j ∧ j ≤ right ∧ j ∉ ban := by
  induction k generalizing ban left with
  | zero =>
    cases ban with
    | nil => exact ⟨left,by omega,by omega,by simp⟩
    | cons a as => simp [List.length_cons] at room
  | succ k ih =>
    by_cases hit : left ∈ ban
    · obtain ⟨rest,len,sub⟩ := remove_once hit
      obtain ⟨j,lo',hi',safe⟩ := ih rest (left+1) (by omega)
      exact ⟨j,by omega,hi',fun hin => safe (sub _ hin (by omega))⟩
    · exact ⟨left,by omega,by omega,hit⟩

-- 先选一条共同空列，再选连续六条空行。清单可以合并列出两端的跟踪位置。
theorem choose_corridors (h b : Int) (occupied : List P)
    (small : 1 ≤ b ∧ 2*b < n ∧ (occupied.length:Int) ≤ 2*b) :
    ∃ q a : Int, 1 ≤ q ∧ q ≤ n ∧ h-21*b ≤ a-6 ∧ a-1 ≤ h-4 ∧
    ∀ p, p ∈ occupied → p.2 ≠ q ∧ (p.1 < a-6 ∨ a-1 < p.1) := by
  obtain ⟨q,ql,qr,qe⟩ := hole occupied.length (occupied.map Prod.snd) 1 n (by
    rw [List.length_map]; omega)
  obtain ⟨j,jl,jr,je⟩ := hole occupied.length
      (occupied.map (fun p => (p.1-(h-21*b))/6)) 0 (2*b) (by
    rw [List.length_map]; omega)
  refine ⟨q,h-21*b+6*j+6,ql,qr,by omega,by omega,?_⟩
  intro p hp
  have ne : (p.1-(h-21*b))/6 ≠ j := fun eq => je (List.mem_map.mpr ⟨p,hp,eq⟩)
  exact ⟨fun eq => qe (List.mem_map.mpr ⟨p,hp,eq⟩),by omega⟩

-- 同一标签的两个横坐标排成 (较小值,较大值)。停车列为偶数 2*j，
-- 缩放到 j 的坐标后只须避开已有列和通道列的下整商。
inductive Parking (n q : Int) : List P → List Int → Prop
  | nil : Parking n q [] []
  | cons {i : P} {j : Int} {is : List P} {js : List Int}
      (inside : 1<2*j ∧ 2*j<n ∧ i.1<2*j ∧ 2*j<i.2 ∧ 2*j≠q)
      (apart : ∀ x, x ∈ js → 2*x+2 ≤ 2*j ∨ 2*j+2 ≤ 2*x)
      (rest : Parking n q is js) : Parking n q (i::is) (j::js)

theorem reserve (intervals : List P) (q : Int)
    (wide : ∀ i, i ∈ intervals →
      1 ≤ i.1 ∧ i.2 ≤ n ∧ 2*(intervals.length:Int)+3 ≤ i.2-i.1) :
    ∃ js, js.length = intervals.length ∧ Parking n q intervals js := by
  induction intervals with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons i is ih =>
    have here := wide i (by simp)
    simp only [List.length_cons] at wide here
    obtain ⟨js,len,park⟩ := ih (by
      intro z hz
      have h := wide z (List.mem_cons_of_mem _ hz)
      omega)
    obtain ⟨j,left,right,fresh⟩ := hole (is.length+1) ((q/2)::js)
      (i.1/2+1) ((i.2-1)/2) (by rw [List.length_cons,len]; omega)
    simp only [List.mem_cons,not_or] at fresh
    refine ⟨j::js,by simp [len],.cons (by omega) ?_ park⟩
    intro x mem
    have neq : x ≠ j := by intro eq; subst x; exact fresh.2 mem
    omega

#print axioms choose_corridors
#print axioms reserve
end ClearRows
