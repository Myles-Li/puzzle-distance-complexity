-- SPDX-License-Identifier: MIT
-- 上沿从左到右，下沿从右到左。取下沿当前最右目标，在未固定部分依次向右交换。
-- 每相固定一列，上一相尚未固定的带保持相对顺序。
import BosboomOrder
namespace Ribbon
open DirectedTRVB ArcNet

variable {A : Type}

inductive Script where
  | done
  | place (left right : Nat) (next : Script)
  deriving Repr

def Script.lines : Script → Nat
  | .done => 0
  | .place _ _ s => s.lines + 1

def Script.boxes : Script → Nat
  | .done => 0
  | .place _ r s => s.boxes + r

def Script.Valid : Script → Prop
  | .done => True
  | .place l r s => s.Valid ∧ l + r = s.lines

theorem Script.bound {s : Script} (h : s.Valid) :
    2 * s.boxes + s.lines ≤ s.lines * s.lines := by
  induction s with
  | done => exact Nat.le_refl 0
  | place l r s ih =>
    obtain ⟨ok,len⟩ := h
    have good := ih ok
    simp only [boxes,lines,Nat.mul_succ,Nat.succ_mul]
    omega

structure Swap (A : Type) where
  col : Nat
  active : A
  passive : A
  deriving Repr

def row (x : A) (i : Nat) : List A → List (Swap A)
  | [] => []
  | y::ys => ⟨i,x,y⟩ :: row x (i+1) ys

inductive Steps : List A → List (Swap A) → List A → Prop
  | done (l : List A) : Steps l [] l
  | swap (l : List A) (x y : A) (r : List A) {w : List (Swap A)} {dst : List A}
      (next : Steps (l ++ y :: x :: r) w dst) :
      Steps (l ++ x :: y :: r) (⟨l.length,x,y⟩ :: w) dst

namespace Steps
variable {u v w : List A} {s t : List (Swap A)}
theorem append (p : Steps u s v) (q : Steps v t w) : Steps u (s ++ t) w := by
  induction p with
  | done => exact q
  | swap l x y r _ ih => exact .swap l x y r (ih q)

theorem suffix (p : Steps u s v) (r : List A) : Steps (u ++ r) s (v ++ r) := by
  induction p with
  | done => exact .done _
  | swap l x y t _ ih =>
    simp only [List.append_assoc,List.cons_append] at ih ⊢
    exact .swap l x y (t ++ r) ih

theorem slide (l r : List A) (x : A) :
    Steps (l ++ x :: r) (row x l.length r) ((l ++ r) ++ [x]) := by
  induction r generalizing l with
  | nil => simp only [List.append_nil,row]; exact .done _
  | cons y r ih =>
    apply Steps.swap l x y r
    have p := ih (l ++ [y])
    simpa only [List.append_assoc,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil] using p

theorem inside (p : Steps u s v) : ∀ z, z ∈ s → z.col + 2 ≤ u.length := by
  induction p with
  | done => simp
  | swap l x y r _ ih =>
    intro z mem
    rcases List.mem_cons.mp mem with rfl | hz
    · simp only [List.length_append,List.length_cons]; omega
    · have b := ih z hz
      simp only [List.length_append,List.length_cons] at b ⊢
      exact b

end Steps

-- 下游程序只读 Script，网格按具体的 Swap 对放置相邻交换框。二者同源。
inductive Align : List A → List A → Script → List (Swap A) → Prop
  | done : Align [] [] .done []
  | place (l r : List A) (x : A) {dst : List A} {s : Script} {q : List (Swap A)}
      (next : Align (l ++ r) dst s q) :
      Align (l ++ x::r) (x::dst) (.place l.length r.length s) (row x l.length r ++ q)

theorem row_len (x : A) (i : Nat) (r : List A) : (row x i r).length = r.length := by
  induction r generalizing i with
  | nil => rfl
  | cons _ r ih => simp [row,ih]

namespace Align
variable {src dst : List A} {s : Script} {q : List (Swap A)}

theorem moves (p : Align src dst s q) : Steps src q dst.reverse := by
  induction p with
  | done => exact .done _
  | place l r x _ ih =>
    rw [List.reverse_cons]
    exact (Steps.slide l r x).append (ih.suffix [x])

theorem sizes (p : Align src dst s q) :
    s.Valid ∧ src.length = s.lines ∧ dst.length = s.lines ∧ q.length = s.boxes := by
  induction p with
  | done => exact ⟨True.intro,rfl,rfl,rfl⟩
  | place l r x _ ih =>
    obtain ⟨ok,ls,ld,lq⟩ := ih
    simp only [Script.Valid,Script.lines,Script.boxes,List.length_append,List.length_cons,
      row_len] at ls ⊢
    exact ⟨⟨ok,ls⟩,by omega,by omega,by omega⟩

theorem bound (p : Align src dst s q) :
    2 * q.length + src.length ≤ src.length * src.length := by
  obtain ⟨ok,ls,_,lq⟩ := p.sizes
  rw [ls,lq]
  exact Script.bound ok

end Align

variable [DecidableEq A]
def peel (x : A) : List A → List A × List A
  | [] => ([],[])
  | y::ys => if x = y then ([],ys) else
    let q := peel x ys
    (y::q.1,q.2)

theorem peel_ok {x : A} {l : List A} (mem : x ∈ l) :
    (peel x l).1 ++ x :: (peel x l).2 = l := by
  induction l with
  | nil => contradiction
  | cons y t ih =>
    by_cases eq : x = y
    · simp [peel,eq]
    · simp [peel,eq,ih ((List.mem_cons.mp mem).resolve_left eq)]

def calculate (src : List A) : List A → Script × List (Swap A)
  | [] => (.done,[])
  | x::dst =>
    let (l,r) := peel x src
    let (s,q) := calculate (l ++ r) dst
    (.place l.length r.length s,row x l.length r ++ q)

theorem remove_mid {l r : List A} {x : A} (h : Apart (l ++ x::r)) :
    Apart (l ++ r) ∧ x ∉ l ++ r := by
  induction l with
  | nil => exact ⟨h.2,h.1⟩
  | cons a l ih =>
    obtain ⟨na,clean⟩ := h
    obtain ⟨cl,dis⟩ := ih clean
    change a ∉ l ++ x::r at na
    simp only [mem_plus,List.mem_cons,not_or] at na
    refine ⟨⟨?_,cl⟩,?_⟩
    · intro ha
      exact (mem_plus.mp ha).elim na.1 na.2.2
    · intro hm
      exact (List.mem_cons.mp hm).elim (Ne.symm na.2.1) dis

theorem correct (src dst : List A) (cl : Apart src) (cd : Apart dst)
    (both : ∀ x, x ∈ src ↔ x ∈ dst) :
    Align src dst (calculate src dst).1 (calculate src dst).2 := by
  induction dst generalizing src with
  | nil =>
    cases src with
    | nil => exact .done
    | cons y t => exact False.elim (List.not_mem_nil y ((both y).mp (by simp)))
  | cons x dst ih =>
    have eq := peel_ok ((both x).mpr (by simp))
    obtain ⟨l,r,hp⟩ : ∃ l r, peel x src = (l,r) := ⟨_,_,rfl⟩
    rw [hp] at eq
    change l ++ x :: r = src at eq
    subst src
    obtain ⟨cr,ne⟩ := remove_mid cl
    obtain ⟨nx,ds⟩ := cd
    have same : ∀ y, y ∈ (l ++ r) ↔ y ∈ dst := by
      intro y
      by_cases ey : y = x
      · subst y
        exact iff_of_false ne nx
      · have b := both y
        simp only [mem_plus,List.mem_cons,ey,false_or] at b ⊢
        exact b
    simp only [calculate,hp]
    exact .place l r x (ih _ cr ds same)

-- 发生交叉的两个标号在本相之后不可能再相遇。
def meets (x : A) (z : Swap A) := z.active = x ∨ z.passive = x

theorem row_info {x : A} {i : Nat} {r : List A} {z : Swap A} (h : z ∈ row x i r) :
    z.active = x ∧ z.passive ∈ r := by
  induction r generalizing i with
  | nil => contradiction
  | cons y r ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl,by simp⟩
    · obtain ⟨ha,hp⟩ := ih h
      exact ⟨ha,List.mem_cons_of_mem _ hp⟩

theorem row_unique {x : A} {i : Nat} {r : List A} {z w : Swap A}
    (cl : Apart r) (hz : z ∈ row x i r) (hw : w ∈ row x i r)
    (eq : z.passive = w.passive) : z = w := by
  induction r generalizing i with
  | nil => contradiction
  | cons y r ih =>
    obtain ⟨ny,cr⟩ := cl
    rcases List.mem_cons.mp hz with rfl | hz <;>
      rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · change y = w.passive at eq
      exact False.elim (ny (eq.symm ▸ (row_info hw).2))
    · change z.passive = y at eq
      exact False.elim (ny (eq ▸ (row_info hz).2))
    · exact ih cr hz hw

theorem right_clean {l r : List A} (h : Apart (l ++ r)) : Apart r := by
  induction l with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem Align.members {src dst : List A} {s : Script} {q : List (Swap A)}
    (p : Align src dst s q) (z : Swap A) (hz : z ∈ q) :
    z.active ∈ src ∧ z.passive ∈ src := by
  induction p with
  | done => contradiction
  | place l r x _ ih =>
    rcases mem_plus.mp hz with hr | h
    · obtain ⟨eq,mem⟩ := row_info hr
      exact ⟨mem_plus.mpr (Or.inr (List.mem_cons.mpr (Or.inl eq))),
        mem_plus.mpr (Or.inr (List.mem_cons_of_mem _ mem))⟩
    · have step (v : A) (hv : v ∈ l ++ r) : v ∈ l ++ x :: r :=
        mem_plus.mpr ((mem_plus.mp hv).imp_right (List.mem_cons_of_mem _))
      exact ⟨step _ (ih h).1,step _ (ih h).2⟩

theorem Align.once {src dst : List A} {s : Script} {q : List (Swap A)} (p : Align src dst s q)
    (cl : Apart src) (z w : Swap A) (hz : z ∈ q) (hw : w ∈ q)
    (same : (z.active = w.active ∧ z.passive = w.passive) ∨
      (z.active = w.passive ∧ z.passive = w.active)) : z = w := by
  induction p with
  | done => contradiction
  | @place l r x dst s q tail ih =>
    obtain ⟨cr,ne⟩ := remove_mid cl
    have no (v : Swap A) (h : v ∈ q) : v.active ≠ x ∧ v.passive ≠ x :=
      ⟨fun e => ne (e ▸ (tail.members v h).1),fun e => ne (e ▸ (tail.members v h).2)⟩
    rcases mem_plus.mp hz with zr | zq <;> rcases mem_plus.mp hw with wr | wq
    · have nr := (right_clean cl).1
      rcases same with h | h
      · exact row_unique (right_clean cr) zr wr h.2
      · exact False.elim (nr ((h.1.symm.trans (row_info zr).1) ▸ (row_info wr).2))
    · obtain ⟨a,b⟩ := no w wq
      have eq := (row_info zr).1
      exact False.elim (same.elim (fun h => a (h.1.symm.trans eq)) (fun h => b (h.1.symm.trans eq)))
    · obtain ⟨a,b⟩ := no z zq
      have eq := (row_info wr).1
      exact False.elim (same.elim (fun h => a (h.1.trans eq)) (fun h => b (h.2.trans eq)))
    · exact ih cr zq wq

end Ribbon

