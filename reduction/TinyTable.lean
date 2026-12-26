-- SPDX-License-Identifier: MIT
import TinyDown

/-!
证明携带的数据表。表是一棵按盘码递增的二叉树，不需要信任构表程序。
每叶给出盘码和一项附注。附注最低六位是深度，其次为 24 进制的牌号，
剩余比特从低到高给出前驱叶的左右分支。每次前驱引用都核对深度严格下降。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1200000

inductive Table where
  | row (c a : Nat)
  | fork (l r : Table)

namespace Table

def lookup : Table → Nat → Nat × Nat
  | .row c a, _ => (c,a)
  | .fork l r, i => if i%2=0 then lookup l (i/2) else lookup r (i/2)

def low : Table → Nat
  | .row c _ => c
  | .fork l _ => low l

def high : Table → Nat
  | .row c _ => c
  | .fork _ r => high r

def size : Table → Nat
  | .row _ _ => 1
  | .fork l r => size l + size r

def Contains : Table → Nat → Nat → Prop
  | .row c a, d, b => c=d ∧ a=b
  | .fork l r, d, b => Contains l d b ∨ Contains r d b

theorem lookup_in (t : Table) (i : Nat) : t.Contains (t.lookup i).1 (t.lookup i).2 := by
  induction t generalizing i with
  | row c a => exact ⟨rfl,rfl⟩
  | fork l r hl hr =>
    rw [lookup,Contains]
    split
    · exact .inl (hl _)
    · exact .inr (hr _)

def ticket (root : Table) (c a : Nat) : Bool :=
  if c=start then decide (a%64=0) else
    let p := root.lookup (a/1536)
    decide (p.2%64+1=a%64) && down p.1 c (a/64%24)

def valid (root : Table) : Table → Bool
  | .row c a => decide (c<32^25) && root.ticket c a
  | .fork l r => decide (l.high<r.low) && valid root l && valid root r

variable {root t l r : Table} {c a j k : Nat}

theorem bounds (t : Table) (h : valid root t=true) : t.low≤t.high := by
  induction t with
  | row => exact Nat.le_refl _
  | fork l r hl hr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have a := hl h.1.2
    have b := hr h.2
    rw [low,high]; omega

theorem ordered (t : Table) (h : valid root t=true) (m : t.Contains c a) :
    t.low≤c ∧ c≤t.high ∧ c<32^25 ∧ root.ticket c a=true := by
  induction t with
  | row d b =>
    simp only [Contains] at m
    obtain ⟨rfl,rfl⟩ := m
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨Nat.le_refl _,Nat.le_refl _,h⟩
  | fork l r hl hr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Contains] at m
    rw [low,high]
    rcases m with m|m
    · obtain ⟨lo,hi,rest⟩ := hl h.1.2 m
      have aux := bounds r h.2
      exact ⟨lo,by omega,rest⟩
    · obtain ⟨lo,hi,rest⟩ := hr h.2 m
      have aux := bounds l h.1.2
      exact ⟨by omega,hi,rest⟩

theorem reached_aux (validity : valid root root=true) (k : Nat)
    (depth : a%64<k) (mem : root.Contains c a) : Reached c (a%64) := by
  induction k generalizing c a with
  | zero => omega
  | succ k ih =>
    have ok := (ordered root validity mem).2.2.2
    unfold ticket at ok
    split at ok
    · rename_i e; rw [e,of_decide_eq_true ok]; exact initial
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨eq,action⟩ := ok
      rw [← eq]
      exact descend (ih (by omega) (root.lookup_in (a/1536))) action


/-- 将排序表展开成从有限索引到不同盘码的单射。 -/
theorem enumerate (t : Table) (h : valid root t=true) :
    ∃ f : Fin t.size → Nat, (∀ i, ∃ a, t.Contains (f i) a) ∧
      ∀ i j, f i=f j → i=j := by
  induction t with
  | row c a =>
    refine ⟨fun _ => c,fun _ => ⟨a,rfl,rfl⟩,?_⟩
    intro i j _
    apply Fin.ext
    have x : i.val<1 := i.isLt
    have y : j.val<1 := j.isLt
    omega
  | fork l r hl hr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨f,fm,fi⟩ := hl h.1.2
    obtain ⟨g,gm,gi⟩ := hr h.2
    have dis (i j) : f i≠g j := by
      obtain ⟨a,ma⟩ := fm i
      obtain ⟨b,mb⟩ := gm j
      have lo := (ordered l h.1.2 ma).2.1
      have hi := (ordered r h.2 mb).1
      omega
    rw [size]
    let flatIndex := fun i : Fin (l.size+r.size) =>
      if u : i.val<l.size then f ⟨i.val,u⟩ else g ⟨i.val-l.size,by omega⟩
    refine ⟨flatIndex,?_,?_⟩
    · intro i
      dsimp only [flatIndex]
      split
      · obtain ⟨a,ma⟩ := fm ⟨i.val,by assumption⟩
        exact ⟨a,Or.inl ma⟩
      · obtain ⟨a,ma⟩ := gm ⟨i.val-l.size,by omega⟩
        exact ⟨a,Or.inr ma⟩
    · intro i j eq
      apply Fin.ext
      dsimp only [flatIndex] at eq
      split at eq <;> split at eq
      · exact congrArg (@Fin.val l.size) (fi _ _ eq)
      · exact False.elim (dis _ _ eq)
      · exact False.elim (dis _ _ eq.symm)
      · have v : i.val-l.size=j.val-l.size := congrArg Fin.val (gi _ _ eq)
        omega

def Window (root t : Table) (j : Nat) := valid root t=true ∧ t.size=j

theorem join (x : Window root l j) (y : Window root r k)
    (sep : decide (l.high<r.low)=true) : Window root (.fork l r) (j+k) := by
  unfold Window at *
  rw [valid,sep,x.1,y.1,size,x.2,y.2]
  exact ⟨rfl,rfl⟩

theorem conclude (pos : 0<j) (h : Window root root j) :
    Forced 5 j 1 65 S (score 5) := by
  obtain ⟨ok,rfl⟩ := h
  obtain ⟨f,fm,fi⟩ := enumerate root ok
  apply many_strict pos f fi
  intro i
  obtain ⟨a,m⟩ := fm i
  exact ⟨(ordered root ok m).2.2.1, a%64, reached_aux ok 64 (by omega) m⟩

end Table



end Geo.Tiny
