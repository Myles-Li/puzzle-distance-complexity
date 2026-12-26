-- 按目标箱段组合清理窗口。输入只含时间、格号、切口、覆盖次数与末段发车数。
import sparse.RatedBands
namespace RatedLine
open TimedDrain
open SharedLine (Spot total total_mono total_add Barrier Banded transpose one_cell)
variable {s : Spec} {d : Dest} {N L t j i b W lo hi c a p z : Nat}

def supply (s : Spec) (d : Dest) (x y t r : Nat) :=
  total r (fun u => if s (t+u)≤x ∧ y≤d (t+u) then 1 else 0)

theorem coverage (x y t r : Nat) :
    hits d (atTime s d) x y t r = supply s d x y t r := by
  unfold hits supply
  apply SharedLine.total_change
  intro j _
  unfold through
  rw [newborn]

inductive Passage (s : Spec) (d : Dest) (L lo hi c : Nat) : Nat → Nat → Prop where
  | start {a : Nat} (above : c<a)
      (entry : ∀ j, lo≤j → j<hi → a≤d j → a≤s j) : Passage s d L lo hi c hi a
  | extend {t r a b : Nat} {u : Table}
      (before : Passage s d L lo hi c t a) (le : a≤b) (inside : b≤L)
      (slot : Window s lo hi t r u) (points : ∀ x, a≤x → x<b → b ∈ u x)
      (full : 2*(b-c)≤supply s d a b t r) : Passage s d L lo hi c (t+r) b

theorem passed (h : Intervals s d N L) (sep : Barrier s d N c)
    (path : Passage s d L lo hi c t z) (endT : t≤N) :
    c<z ∧ hi≤t ∧ ∀ j, marked d lo hi z j → z ≤ atTime s d t j := by
  induction path with
  | start above entry =>
    refine ⟨above,Nat.le_refl _,?_⟩
    intro j m
    exact Nat.le_trans (entry j m.1 m.2.1 m.2.2) (no_retreat h endT m.2.1)
  | @extend t r u v table _prev le inside slot points full ih =>
    obtain ⟨low,ht,old⟩ := ih (by omega)
    refine ⟨by omega,by omega,local_clean h sep low le inside ht endT slot ?_ points ?_⟩
    · intro j m
      exact old j ⟨m.1,m.2.1,Nat.le_trans le m.2.2⟩
    · rw [coverage];exact full

-- 同一组期限可以使用多个目标值，每个值只需自己的区间链。
structure Group where
  bot : Nat
  top : Nat
  endMark : Nat
  base : Nat

def Group.contains (g : Group) (x : Nat) := g.bot≤x ∧ x≤g.top
instance (g : Group) (x : Nat) : Decidable (g.contains x) := by
  unfold Group.contains;infer_instance

def Group.tax (g : Group) (d : Dest) (j : Nat) :=
  if g.endMark≤j ∧ g.contains (d j) then 1 else 0

def Group.cert (g : Group) (s : Spec) (d : Dest) (N L a b : Nat) :=
  Barrier s d N g.base ∧
  ∀ j, a≤j → j<a+b → j<g.endMark → g.contains (d j) →
    ∃ t, t≤a+b ∧ Passage s d L a g.endMark g.base t (d j)

theorem late_if_due {g : Group} (h : Intervals s d N L) (endW : a+b≤N)
    (cert : g.cert s d N L a b) (ja : a≤j) (jb : j<a+b) (gd : g.contains (d j)) :
    due s d (a+b) j ≤ g.tax d j := by
  by_cases late : g.endMark≤j
  · unfold due Group.tax
    rw [if_pos (And.intro late gd)]
    split <;> omega
  obtain ⟨t,within,path⟩ := cert.2 j ja jb (by omega) gd
  obtain ⟨_,stop,m⟩ := passed h cert.1 path (by omega)
  have present := m j ⟨ja,by omega,Nat.le_refl _⟩
  have ub := stay (a:=t) (b:=a+b-t) h (by omega) (show j<t by omega)
  rw [show t+(a+b-t)=a+b by omega] at ub
  unfold due
  rw [if_neg (by omega : ¬atTime s d (a+b) j < d j)]
  exact Nat.zero_le _

def Served (s : Spec) (d : Dest) (N L a b stock : Nat) :=
  ∃ m, ∃ f : Nat → Group,
    (∀ j, a≤j → j<a+b → ∃ i, i<m ∧ (f i).contains (d j)) ∧
    (∀ i, i<m → (f i).cert s d N L a b) ∧
    total m (fun i => span a b ((f i).tax d)) ≤ stock

theorem new_inventory {stock : Nat} (h : Intervals s d N L) (endW : a+b≤N)
    (g : Served s d N L a b stock) : span a b (due s d (a+b)) ≤ stock := by
  obtain ⟨m,f,cover,cert,totalCost⟩ := g
  have point : span a b (due s d (a+b)) ≤
      span a b (fun t => total m (fun i => (f i).tax d t)) := by
    apply span_le
    intro j ja jb
    obtain ⟨i,hi,gd⟩ := cover j ja jb
    have u := Freight.value_below (F:=fun i => (f i).tax d j) i hi
    exact Nat.le_trans (late_if_due h endW (cert i hi) ja jb gd) u
  rw [span_flip a b m (fun t i => (f i).tax d t)] at point
  exact Nat.le_trans point totalCost

-- 此接口用可见的计数替代期末残量前提，不需要在输入表中给出任何中途库存。
structure Check (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (N L cheap W stock a b : Nat) : Prop where
  windows : ∃ w, w≤W ∧ Segments s a b w
  later : Later s a b
  own : ∀ t, a≤t → t<a+b → ∀ q, a≤q → q<a+b → S t q ≤ recent q
  other : ∀ t, a≤t → t<a+b → ∀ q, q<a → S t q ≤ cheap + exc q
  rooms : Served s d N L a b stock

inductive Dates (s : Spec) (d : Dest) (S : Rated.Rate)
    (recent exc : Dest) (N L cheap W stock : Nat) : Nat → Nat → Prop where
  | nil : Dates s d S recent exc N L cheap W stock 0 0
  | next {a b r : Nat} (prev : Dates s d S recent exc N L cheap W stock a r)
      (ep : Check s d S recent exc N L cheap W stock a b) :
      Dates s d S recent exc N L cheap W stock (a+b) (r+1)

variable {S : Rated.Rate} {cheap stock r : Nat} {recent exc : Dest}

theorem calendar_of_dates (h : Intervals s d N L) (len : a≤N)
    (dates : Dates s d S recent exc N L cheap W stock a r) :
    Calendar s d S recent exc cheap W stock a r := by
  induction dates with
  | nil => exact .nil
  | next _ ep ih =>
    exact .next (ih (by omega)) ⟨ep.windows,ep.later,ep.own,ep.other,
      new_inventory h len ep.rooms⟩

def ledger_of_dates (h : Intervals s d N L)
    (dates : Dates s d S recent exc N L cheap W stock N r) :
    Rated.Ledger s d S N :=
  ⟨recent,exc,cheap,W,stock,r,calendar_of_dates h (Nat.le_refl _) dates⟩

#print axioms passed
#print axioms new_inventory
#print axioms calendar_of_dates
end RatedLine
