-- 有向顶点按入、中、出三点展开。真实无向 Hamilton 路强制中点的两条边。
import LoopLine
namespace LoopLock.Network
open LoopLock

inductive Pin (α : Type) where
  | I (x : α)
  | M (x : α)
  | O (x : α)
  deriving DecidableEq

open Pin
variable {α : Type}

def owner : Pin α → α
  | I x => x
  | M x => x
  | O x => x

def expand : List α → List (Pin α)
  | [] => []
  | x::xs => I x :: M x :: O x :: expand xs

theorem expand_cat (xs ys : List α) :
    expand (xs++ys)=expand xs++expand ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [expand,ih]

theorem expand_len (xs : List α) : (expand xs).length=3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [expand,List.length_cons,ih]; omega

theorem expand_mem {x : Pin α} {xs : List α} :
    x ∈ expand xs ↔ owner x ∈ xs := by
  induction xs with
  | nil => simp [expand]
  | cons i xs ih =>
    rw [expand,List.mem_cons,List.mem_cons,List.mem_cons,ih]
    cases x <;> simp [owner]

theorem expand_diff {xs : List α} (h : uniq xs) : uniq (expand xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    simp only [expand,uniq,List.mem_cons,expand_mem]
    simp [owner,h.1,ih h.2]

theorem Enumeration.expandEnum {S : α → Prop} {xs : List α} (e : Enumeration S xs) :
    Enumeration (fun p => S (owner p)) (expand xs) :=
  ⟨expand_diff e.diff,fun _ => expand_mem.trans (e.mem _)⟩

variable [DecidableEq α]
def wire (arc : α → α → Bool) : Pin α → Pin α → Bool
  | I x, M y => decide (x=y)
  | M x, I y => decide (x=y)
  | M x, O y => decide (x=y)
  | O x, M y => decide (x=y)
  | O x, I y => arc x y
  | I x, O y => arc y x
  | _, _ => false

theorem wire_sym (arc : α → α → Bool) (x y : Pin α) :
    wire arc x y=true → wire arc y x=true := by
  cases x <;> cases y <;> simp [wire] <;> exact Eq.symm

theorem wire_ne {arc : α → α → Bool} {x y : Pin α} (h : wire arc x y=true) : x ≠ y := by
  intro e
  subst x
  cases y <;> cases h

theorem wire_M {arc : α → α → Bool} {x : α} {p : Pin α} (h : wire arc (M x) p=true) :
    p=I x ∨ p=O x := by
  cases p <;> simp [wire] at h ⊢ <;> exact h.symm

theorem wire_I {arc : α → α → Bool} {x : α} {p : Pin α} (h : wire arc (I x) p=true) :
    p=M x ∨ ∃ y, p=O y ∧ arc y x=true := by
  cases p with
  | I => cases h
  | M y => simp [wire] at h; exact Or.inl (congrArg M h.symm)
  | O y => exact Or.inr ⟨_,rfl,h⟩

theorem wire_O {arc : α → α → Bool} {x : α} {p : Pin α} (h : wire arc (O x) p=true) :
    p=M x ∨ ∃ y, p=I y ∧ arc x y=true := by
  cases p with
  | I y => exact Or.inr ⟨_,rfl,h⟩
  | M y => simp [wire] at h; exact Or.inl (congrArg M h.symm)
  | O => cases h

-- DNet 的四条要求只有两个端点存在，且弧不能进源或出汇。
structure DNet (S : α → Prop) (arc : α → α → Bool) (s t : α) : Prop where
  source : S s
  sink : S t
  first : ∀ x, S x → arc x s ≠ true
  last : ∀ x, S x → arc t x ≠ true

variable {S : α → Prop} {arc : α → α → Bool} {s t : α}
abbrev PinSet (S : α → Prop) (p : Pin α) := S (owner p)
abbrev Wired (arc : α → α → Bool) (p q : Pin α) := wire arc p q=true

theorem DNet.leafI (g : DNet S arc s t) : leaf (PinSet S) (Wired arc) (I s) := by
  have u : ∀ p, PinSet S p → Wired arc (I s) p → p=M s := by
    intro p hp h
    rcases wire_I h with e|⟨y,e,a⟩
    · exact e
    · subst p; exact False.elim (g.first _ hp a)
  exact fun a b ha hb x y => (u _ ha x).trans (u _ hb y).symm

theorem DNet.leafO (g : DNet S arc s t) : leaf (PinSet S) (Wired arc) (O t) := by
  have u : ∀ p, PinSet S p → Wired arc (O t) p → p=M t := by
    intro p hp h
    rcases wire_O h with e|⟨y,e,a⟩
    · exact e
    · subst p; exact False.elim (g.last _ hp a)
  exact fun a b ha hb x y => (u _ ha x).trans (u _ hb y).symm

variable {rank : Pin α → Int} {m : Int}

theorem DNet.two (g : DNet S arc s t) (L : Line (PinSet S) (Wired arc) rank m)
    {p : Pin α} (hp : PinSet S p) (ne : p≠I s) (ne' : p≠O t) :
    ∃ a b, PinSet S a ∧ PinSet S b ∧ a≠b ∧ near (rank p) (rank a) ∧ near (rank p) (rank b) :=
  L.two (s:=I s) (t:=O t) g.source g.sink g.leafI g.leafO (by intro e; cases e) hp ne ne'

theorem DNet.middle (g : DNet S arc s t) (L : Line (PinSet S) (Wired arc) rank m)
    {x : α} (hx : S x) : near (rank (I x)) (rank (M x)) ∧ near (rank (M x)) (rank (O x)) := by
  obtain ⟨a,b,ha,hb,ne,na,nb⟩ := g.two L (p:=M x) hx (by simp) (by simp)
  have l := wire_M (L.adj (M x) a hx ha na)
  have r := wire_M (L.adj (M x) b hx hb nb)
  rcases l with l|l <;> rcases r with r|r <;> subst a <;> subst b
  · exact False.elim (ne rfl)
  · exact ⟨na.flip,nb⟩
  · exact ⟨nb.flip,na⟩
  · exact False.elim (ne rfl)

#print axioms DNet.middle
end LoopLock.Network
