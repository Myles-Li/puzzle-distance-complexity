-- 不必另配连通圈。平衡有向图逐步走逆向欧拉路，每次重启取剩余边中编号最小的终点。
import sparse.MatchTree
namespace MultiMatch
open SharedLine Freight
namespace Euler

variable {N K L i j p q a r x y k : Nat} {f g d s : Nat → Nat}

def occurs (s : Nat → Nat) (p i : Nat) := if s i=p then 1 else 0
def mark (N : Nat) (f s : Nat → Nat) (p : Nat) := total N (fun i => occurs s p (f i))
def Closed (N : Nat) (s d : Nat → Nat) :=
  ∀ z, total N (occurs s z)=total N (occurs d z)

structure Order (N i : Nat) (f : Nat → Nat) : Prop where
  sep : Sep i f
  valid : ∀ x, x<i → f x<N

theorem Order.grow (w : Order N i f) (xN : x<N) (fresh : ¬Covers i f x) :
    Order N (i+1) (push i f x) := ⟨push_sep w.sep fresh,push_all (P:=fun y => y<N) w.valid xN⟩

theorem Order.le (w : Order N i f) : i≤N :=
  inc_card w.sep (M:=N) (g:=id) (fun x hx => ⟨_,w.valid x hx,rfl⟩)

theorem Order.lost (_w : Order N i f) (iN : i<N) : ∃ x, x<N ∧ ¬Covers i f x := by
  apply Classical.byContradiction
  intro no
  have full (x : Nat) (hx : x<N) : Covers i f x :=
    Classical.byContradiction (fun v => no ⟨x,hx,v⟩)
  have y := inc_card (N:=N) (f:=id) (fun _ _ _ _ e => e) full
  omega

def Order.exact (w : Order N N f) : Perm N := by
  have full (x : Nat) (hx : x<N) : Covers N f x := by
    apply Classical.byContradiction
    intro no;have := (w.grow hx no).le;omega
  exact ⟨f,w.valid,w.sep,full⟩

theorem Order.limit (w : Order N i f) (s : Nat → Nat) (p : Nat) :
    mark i f s p ≤ total N (occurs s p) :=
  inc_total w.sep (M:=N) (g:=id) (fun x hx => ⟨_,w.valid x hx,rfl⟩) (occurs s p)

theorem taken (p : Nat) (seen : ∀ x, x<N → d x=p → Covers i f x) :
    total N (occurs d p) ≤ mark i f d p := by
  let val := fun x y => if x=f y then occurs d p x else 0
  have hit (x : Nat) (hx : x<N) : occurs d p x ≤ total i (val x) := by
    by_cases eq : d x=p
    · obtain ⟨y,hy,e⟩ := seen x hx eq
      have h := value_below (F:=val x) y hy
      simpa only [val,e,if_true] using h
    simp [occurs,eq]
  have z := total_mono N hit
  rw [transpose] at z
  refine Nat.le_trans z ?_
  apply total_mono
  intro y _
  have e : (fun x => val x y) = (fun x => occurs d p (f y) * (if x=f y then 1 else 0)) := by
    funext x
    by_cases eq : x=f y
    · simp [val,eq]
    simp [val,eq]
  rw [e,total_mul,one_cell]
  split <;> simp

def before (s f : Nat → Nat) (i : Nat) :=
  if i=0 then 0 else s (f (i-1))

def distance (s d f : Nat → Nat) (i : Nat) := d (f i)-before s f i

structure Walk (N K : Nat) (s d : Nat → Nat) (i : Nat) (f : Nat → Nat) (root : Nat) : Prop where
  used : Order N i f
  closed : ∀ z, mark i f s z + (if root=z then 1 else 0) =
    mark i f d z + (if before s f i=z then 1 else 0)
  early : ∀ x, x<N → ¬Covers i f x → root ≤ d x
  bound : root≤K
  price : total i (distance s d f) = root
  ahead : ∀ j, j<i → before s f j≤d (f j)

theorem empty (N K : Nat) (s d : Nat → Nat) : Walk N K s d 0 id 0 := by
  refine ⟨⟨fun _ _ h => by omega,fun _ h => by omega⟩,?_,fun _ _ _ => Nat.zero_le _,
    Nat.zero_le _,rfl,fun _ h => by omega⟩
  intro z
  simp [mark,total,before]

theorem Walk.pick (w : Walk N K s d i f r) (bal : Closed N s d) (iN : i<N) :
    ∃ x, x<N ∧ ¬Covers i f x ∧
      (d x=before s f i ∨ (before s f i=r ∧ ∀ y, y<N → ¬Covers i f y → d x≤d y)) := by
  by_cases yes : ∃ x, x<N ∧ ¬Covers i f x ∧ d x=before s f i
  · obtain ⟨x,hx,no,eq⟩ := yes
    exact ⟨_,hx,no,Or.inl eq⟩
  let p := before s f i
  have eq : p=r := by
    have h : ∀ x, x<N → d x=p → Covers i f x := by
      intro x hx ex
      exact Classical.byContradiction (fun n => yes ⟨x,hx,n,ex⟩)
    have u := taken (d:=d) p h
    have v := w.used.limit s p
    rw [bal p] at v
    have q := w.closed p
    change _ = _+(if p=p then 1 else 0) at q
    rw [if_pos rfl] at q
    split at q
    · omega
    omega
  obtain ⟨x,⟨hx,no⟩,low⟩ := minimum d (w.used.lost iN)
  exact ⟨_,hx,no,Or.inr ⟨eq,fun y hy f => low y ⟨hy,f⟩⟩⟩

#print axioms Walk.pick
end Euler
end MultiMatch

namespace MultiMatch.Euler
open SharedLine Freight
variable {N K L i j p q a r x y k : Nat} {f g d s : Nat → Nat}

theorem was (s f : Nat → Nat) (x : Nat) (ji : j≤i) :
    before s (push i f x) j=before s f j := by
  unfold before
  by_cases e : j=0
  · simp [e]
  rw [push_old (show j-1<i by omega)]

theorem paid (s d f : Nat → Nat) (x i : Nat) :
    total (i+1) (distance s d (push i f x)) =
      total i (distance s d f) + (d x-before s f i) := by
  rw [total]
  have same : total i (distance s d (push i f x))=total i (distance s d f) := by
    apply total_change
    intro j hj
    rw [distance,push_old hj,was _ _ _ (Nat.le_of_lt hj)]
    rfl
  rw [same,distance,push_here,was _ _ _ (Nat.le_refl _)]

theorem Walk.more (w : Walk N K s d i f r) (bal : Closed N s d) (iN : i<N)
    (fits : ∀ x, x<N → d x≤K) :
    ∃ g b, Walk N K s d (i+1) g b := by
  obtain ⟨x,hx,fresh,ch⟩ := w.pick bal iN
  let b := r+(d x-before s f i)
  have good : before s f i≤d x := by
    have := w.early x hx fresh
    rcases ch with eq|⟨eq,_⟩ <;>omega
  have same : d x=before s f i ∧ b=r ∨
      before s f i=r ∧ b=d x ∧ ∀ y, y<N → ¬Covers i f y → d x≤d y := by
    dsimp only [b]
    rcases ch with eq|⟨eq,small⟩
    · exact Or.inl ⟨eq,by omega⟩
    exact Or.inr ⟨eq,by omega,small⟩
  refine ⟨push i f x,b,w.used.grow hx fresh,?_,?_,?_,?_,?_⟩
  · intro z
    have prev := w.closed z
    have next : before s (push i f x) (i+1)=s x := by simp [before]
    rw [next,mark,mark,push_weight,push_weight]
    change mark i f s z + (if s x=z then 1 else 0) + _ =
      mark i f d z + (if d x=z then 1 else 0) + _
    rcases same with ⟨eq,b0⟩|⟨eq,b0,_⟩
    · rw [eq,b0];omega
    rw [eq] at prev
    rw [b0];omega
  · intro y hy unused
    have no : ¬Covers i f y := fun h => unused (push_cov.mpr (Or.inl h))
    rcases same with ⟨_,b0⟩|⟨_,b0,small⟩
    · rw [b0];exact w.early y hy no
    rw [b0];exact small _ hy no
  · rcases same with ⟨_,b0⟩|⟨_,b0,_⟩
    · rw [b0];exact w.bound
    rw [b0];exact fits x hx
  · rw [paid,w.price]
  · intro j hj
    by_cases eq : j=i
    · subst j;rw [was _ _ _ (Nat.le_refl _),push_here];exact good
    rw [was _ _ _ (by omega),push_old (show j<i by omega)]
    exact w.ahead _ (by omega)

theorem ordered (bal : Closed N s d) (fits : ∀ x, x<N → d x≤K) :
    ∃ a : Perm N, (∀ j, j<N → before s a j ≤ d (a j)) ∧
      total N (distance s d a) ≤ K := by
  have build : ∀ i, i≤N → ∃ f r, Walk N K s d i f r := by
    intro i
    induction i with
    | zero => intro _;exact ⟨_,_,empty _ _ _ _⟩
    | succ i ih =>
      intro hi
      obtain ⟨f,r,w⟩ := ih (by omega)
      exact w.more bal hi fits
  obtain ⟨f,r,w⟩ := build N (Nat.le_refl _)
  exact ⟨w.used.exact,w.ahead,Nat.le_trans (Nat.le_of_eq w.price) w.bound⟩

#print axioms ordered
end MultiMatch.Euler
