-- SPDX-License-Identifier: MIT
-- 与确定性 DFS 生成器等值的带计数实现。计一次有界记录的比较、一次单元访问
-- 或一次列表结点访问。布尔查询在每个树结点展开，逐一核算，没有计作常数的闭包查询。
import RouteArea

namespace Upper.Effort
open TileCharge Units

structure Meter (α : Type) where
  out : α
  cost : Nat

variable {α : Type}

def pick (f : α → Meter Bool) : List α → Meter (Option α)
  | [] => ⟨none,1⟩
  | x::xs =>
    let z := f x
    if z.out then ⟨some x,z.cost+1⟩ else
      let a := pick f xs
      ⟨a.out,z.cost+1+a.cost⟩

theorem pick_eq (f : α → Meter Bool) (g : α → Bool) (eq : ∀ x, (f x).out = g x)
    (xs : List α) : (pick f xs).out = Scan.pick g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [pick,eq,Scan.pick]
    split <;> first | rfl | exact ih

theorem pick_bound {f : α → Meter Bool} {C : Nat}
    (h : ∀ x, (f x).cost ≤ C) (xs : List α) : (pick f xs).cost ≤ (C+1)*xs.length+1 := by
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    have := h x
    simp only [pick,List.length_cons,Nat.mul_succ]
    split <;> simp only <;> omega

-- 方块固定有四个格，按最多四次坐标比较计。
def test : Tree → Cell → Meter Bool
  | .dot p,x => ⟨decide (x = p),1⟩
  | .box m,x => ⟨decide (x ∈ m.labels),4⟩
  | .join a b _,x =>
    let left := test a x
    let right := test b x
    ⟨left.out || right.out,left.cost+right.cost+1⟩

theorem test_eq (t : Tree) (x : Cell) :
    (test t x).out = t.test x ∧ (test t x).cost+1 ≤ 5*t.units.length := by
  induction t with
  | dot => exact ⟨rfl,by change 1+1 ≤ 5*1; decide⟩
  | box => exact ⟨rfl,by change 4+1 ≤ 5*1; decide⟩
  | join a b p ia ib =>
    refine ⟨?_,?_⟩
    · simp only [test,Tree.test,ia.1,ib.1]
    simp only [test,Tree.units,List.length_append]
    omega

def seek (t : Tree) (u : Unit) := pick (test t) (neighbors u.gate)

def next (t : Tree) (s : Net) :=
  pick (fun u => let h := seek t u; ⟨h.out.isSome,h.cost⟩) s

variable {s r : Net} {t : Tree} {u : Unit} {k N : Nat}

theorem seek_eq (t : Tree) (u : Unit) : (seek t u).out = Units.seek t u :=
  pick_eq _ _ (fun x => (test_eq t x).1) _

theorem next_eq (t : Tree) (r : Net) : (next t r).out = Units.next t r := by
  unfold next Units.next
  apply pick_eq
  intro v
  simp [seek_eq]

theorem seek_bound (le : t.units.length ≤ N) (u : Unit) : (seek t u).cost ≤ 20*N+5 := by
  have bound (p : Cell) : (test t p).cost ≤ 5*N := by have := (test_eq t p).2; omega
  have h := pick_bound bound (neighbors u.gate)
  change (seek t u).cost ≤ (5*N+1)*4+1 at h
  omega

theorem next_bound (a : t.units.length ≤ N) (b : r.length ≤ N) :
    (next t r).cost ≤ (20*N+6)*N+1 :=
  Nat.le_trans (pick_bound (f := fun u => let z := seek t u; ⟨z.out.isSome,z.cost⟩)
    (seek_bound a) r) (Nat.add_le_add_right (Nat.mul_le_mul_left _ b) _)

def erase (u : Unit) : Net → Meter Net
  | [] => ⟨[],1⟩
  | a::s =>
    if u = a then ⟨s,1⟩ else
      let rest := erase u s
      ⟨a::rest.out,rest.cost+1⟩

theorem erase_eq (u : Unit) (s : Net) :
    (erase u s).out = remove u s ∧ (erase u s).cost ≤ s.length+1 := by
  induction s with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons a s ih =>
    simp only [erase,remove,List.length_cons]
    split
    · exact ⟨rfl,by simp⟩
    exact ⟨congrArg (List.cons a) ih.1,Nat.add_le_add_right ih.2 1⟩

#print axioms next_eq
#print axioms next_bound

def root : Tree → Meter Cell
  | .dot p => ⟨p,1⟩
  | .box m => ⟨m.g,1⟩
  | .join a _ _ =>
    let l := root a
    ⟨l.out,l.cost+1⟩

theorem root_eq (t : Tree) :
    (root t).out = t.root ∧ (root t).cost ≤ t.units.length ∧ 0 < t.units.length := by
  induction t with
  | dot | box => exact ⟨rfl,Nat.le_refl _,Nat.zero_lt_succ _⟩
  | join a b p ia ib =>
    rw [root,Tree.root,Tree.units,List.length_append]
    exact ⟨ia.1,by simp only;omega,by omega⟩

-- 计数版与不带计数的激活完全同步。每个分支中的递归值只计算一次。
def grow : Nat → Tree → Net → Meter Tree
  | 0,t,_ => ⟨t,1⟩
  | k+1,t,r =>
    let step := next t r
    match step.out with
    | none => ⟨t,step.cost+1⟩
    | some u =>
      let corner := seek t u
      let backup := root t
      let p := corner.out.getD backup.out
      let rest := erase u r
      let z := grow k (.join t u.tree p) rest.out
      ⟨z.out,step.cost+corner.cost+backup.cost+rest.cost+5+z.cost⟩

theorem grow_eq (k : Nat) (t : Tree) (r : Net) : (grow k t r).out = Units.grow k t r := by
  induction k generalizing t r with
  | zero => rfl
  | succ k ih =>
    simp only [grow,Units.grow,next_eq]
    cases Units.next t r with
    | none => rfl
    | some u => simp only [seek_eq,(root_eq t).1,(erase_eq u r).1,ih]

def roundPrice (N : Nat) := 30*(N+1)*(N+1)

theorem grow_bound (k : Nat) (cut : Split s t r) :
    (grow k t r).cost ≤ k*roundPrice s.length + 1 := by
  induction k generalizing t r with
  | zero => simp [grow]
  | succ k ih =>
    have len := cut.length
    have small : t.units.length ≤ s.length := by omega
    have few : r.length ≤ s.length := by omega
    have search := next_bound small few
    have margin : (20*s.length+6)*s.length+1 + (20*s.length+5) +
        s.length + (s.length+1) + 5 ≤ roundPrice s.length := by
      have := Nat.zero_le (s.length*s.length)
      unfold roundPrice
      rw [Nat.mul_succ,Nat.add_mul,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc 20,Nat.mul_assoc 30]
      omega
    rw [Nat.succ_mul]
    simp only [grow,next_eq]
    cases hit : Units.next t r with
    | none =>
      have := Nat.zero_le (k*roundPrice s.length)
      simp only
      omega
    | some u =>
      obtain ⟨mem,lit,adj⟩ := picked hit
      have nextCut := (insert_ok cut mem lit adj).1
      have tail := ih nextCut
      have c := seek_bound small u
      have d := (root_eq t).2.1
      have e := (erase_eq u r).2
      simp only [seek_eq,(root_eq t).1,(erase_eq u r).1]
      omega

def build (u : Unit) (s : Net) : Meter Tree :=
  let first := erase u s
  let count := s.length
  let a := grow count u.tree first.out
  ⟨a.out,first.cost+count+1+a.cost⟩

def activationPrice (N : Nat) := N*roundPrice N + 2*N + 3

theorem build_eq (u : Unit) (s : Net) : (build u s).out = Units.build u s := by
  simp only [build,Units.build,grow_eq,(erase_eq u s).1]

theorem build_bound (h : Packed s) (mem : u ∈ s) :
    (build u s).cost ≤ activationPrice s.length := by
  obtain ⟨hr,dis,cov,cnt,_⟩ := remove_ok h mem
  have eq : u.tree.units = [u] := by cases u <;> rfl
  have cut : Split s u.tree (remove u s) :=
    ⟨u.good,hr,dis,fun v => by simp [cov v,eq],fun w => by simp [cnt w,eq,total]⟩
  have cap := grow_bound s.length cut
  have first := erase_eq u s
  simp only [build,activationPrice,first.1]
  omega

#print axioms grow_eq
#print axioms grow_bound
#print axioms build_eq
#print axioms build_bound

-- MARKER
end Upper.Effort
