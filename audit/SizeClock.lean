-- SPDX-License-Identifier: MIT
-- 为实际筛选程序计费。一次空调用收一单位，桶分裂两次扫描，最后一层向胜者扫描。
-- 归约调用、电路代入和末层验叶各按一次计入，未把它们解释为单次图灵机转移。
import SizePrune
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace SizeGate
open Mode Threshold
variable {X : Type}

def timedBucket : Nat → Nat → List (Row X) → List X × Nat
  | 0,_,[] => ([],1)
  | 0,_,x::xs => ([(winner x xs).owner],1+(x::xs).length)
  | _+1,_,[] => ([],1)
  | d+1,lo,x::xs =>
    let ys := x::xs
    let mid := lo+2^d
    let l := timedBucket d lo (ys.filter (fun z => decide (z.key<mid)))
    let r := timedBucket d mid (ys.filter (fun z => decide (mid≤z.key)))
    (l.1++r.1,1+2*ys.length+l.2+r.2)

theorem timed_eq (d lo : Nat) (L : List (Row X)) :
    (timedBucket d lo L).1=bucket d lo L := by
  induction d generalizing lo L with
  | zero => cases L <;> simp [bucket,timedBucket]
  | succ d ih => cases L <;> simp [bucket,timedBucket,ih]

theorem split_lengths (m : Nat) (L : List (Row X)) :
    (L.filter (fun z => decide (z.key<m))).length +
    (L.filter (fun z => decide (m≤z.key))).length = L.length := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    by_cases e : z.key<m
    · have f : ¬m≤z.key := by omega
      simp [e,f]; omega
    have f : m≤z.key := by omega
    simp [e,f]; omega

theorem bucket_cost (d lo : Nat) (L : List (Row X)) :
    (timedBucket d lo L).2≤1+(4*d+1)*L.length := by
  induction d generalizing lo L with
  | zero => cases L <;> simp [timedBucket]
  | succ d ih =>
    cases L with
    | nil => simp [timedBucket]
    | cons z zs =>
      let m := lo+2^d
      let l := (z::zs).filter (fun z => decide (z.key<m))
      let r := (z::zs).filter (fun z => decide (m≤z.key))
      have a := ih lo l
      have b := ih m r
      have p : l.length+r.length=(z::zs).length := split_lengths m _
      have f := congrArg (fun q => (4*d+1)*q) p
      dsimp only at f
      rw [Nat.mul_add] at f
      have u : 0<(z::zs).length := Nat.succ_pos _
      change 1+2*(z::zs).length+(timedBucket d lo l).2+(timedBucket d m r).2 ≤ _
      rw [show 4*(d+1)+1=4*d+1+4 by omega,Nat.add_mul (4*d+1) 4]
      omega

def RowsBound (C : Circuit) (F : Ask) (H : Nat) :=
  ∀ B, size B≤size C → (F B).length≤H

theorem queries_len {C : Circuit} {F : Ask} {H : Nat}
    (h : RowsBound C F H) (u : Mode) (L a s j : Nat) (xs : List Bits) :
    (queries (lines C F u L a s j) xs).length ≤ H*xs.length := by
  induction xs with
  | nil => simp [queries]
  | cons x xs ih =>
    rw [queries,List.length_append,List.length_map,List.length_cons,Nat.mul_succ]
    have size0 : (lines C F u L a s j x).length≤H := by
      rw [lines,List.length_map]
      exact h _ (size_restrict C x)
    omega

theorem branch_len (j : Nat) (xs : List Bits) :
    (expand (child false j) (child true j) xs).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [expand,List.length_cons,ih]; omega

-- 记录处理单位中含每个父项、每个子项的代入与归约、每个原始查询和桶扫描。
def timedLayers (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) :
    Nat → List Bits × Nat
  | 0 => ([[]],1)
  | j+1 =>
    let p := timedLayers C F u L a s d j
    let e := expand (child false j) (child true j) p.1
    let qs := queries (lines C F u L a s (j+1)) e
    let win := timedBucket (d (j+1)) 0 qs
    (if e.length≤win.1.length then e else win.1,
     p.2+1+p.1.length+2*e.length+qs.length+win.2)

def timedSolve (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) :=
  let p := timedLayers C F u L a s d C.vars
  (takeWitness C p.1,p.2+p.1.length)

theorem layers_eq (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) (j : Nat) :
    (timedLayers C F u L a s d j).1=search C F u L a s d j := by
  unfold search
  induction j with
  | zero => rfl
  | succ j ih => simp only [timedLayers,frontier,prune,timed_eq,ih]

theorem timed_solve_eq (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) :
    (timedSolve C F u L a s d).1=runSAT C F u L a s d := by
  simp only [timedSolve,layers_eq,runSAT]


def quota (H D W : Nat) := 2+5*W+(4*D+2)*(H*(2*W))
def traceBound (v H D W : Nat) := 1+v*quota H D W+W

theorem layers_cost {C : Circuit} {F : Ask} {u : Mode} {L a s H D W : Nat}
    {d : Nat → Nat} (h : RowsBound C F H) (depth : ∀ j, j≤C.vars → d j≤D)
    (front : ∀ j, j≤C.vars → (search C F u L a s d j).length≤W)
    (t : Nat) (ht : t≤C.vars) :
    (timedLayers C F u L a s d t).2 ≤ 1+t*quota H D W := by
  induction t with
  | zero => simp [timedLayers]
  | succ t ih =>
    let p := timedLayers C F u L a s d t
    let e := expand (child false t) (child true t) p.1
    let q := queries (lines C F u L a s (t+1)) e
    let win := timedBucket (d (t+1)) 0 q
    have prior : p.2≤1+t*quota H D W := ih (by omega)
    have np : p.1.length≤W := by
      dsimp only [p]; rw [layers_eq]; exact front t (by omega)
    have ne : e.length≤2*W := by rw [show e.length=2*p.1.length from branch_len _ _]; omega
    have nq : q.length≤H*(2*W) := Nat.le_trans (queries_len h _ _ _ _ _ _) (Nat.mul_le_mul_left _ ne)
    have nw : win.2≤1+(4*d (t+1)+1)*q.length := bucket_cost _ _ _
    have hd := depth (t+1) ht
    have qsum := Nat.mul_le_mul (show 4*d (t+1)+1+1≤4*D+2 by omega) nq
    rw [Nat.add_mul (4*d (t+1)+1) 1,Nat.one_mul] at qsum
    have used : 1+p.1.length+2*e.length+q.length+win.2≤quota H D W := by
      unfold quota; omega
    change p.2+1+p.1.length+2*e.length+q.length+win.2≤_
    rw [Nat.succ_mul t]
    omega

theorem trace_cost {C : Circuit} {F : Ask} {u : Mode} {L a s H D W : Nat}
    {d : Nat → Nat} (h : RowsBound C F H) (depth : ∀ j, j≤C.vars → d j≤D)
    (front : ∀ j, j≤C.vars → (search C F u L a s d j).length≤W) :
    (timedSolve C F u L a s d).2 ≤ traceBound C.vars H D W := by
  simp only [timedSolve,traceBound,layers_eq]
  exact Nat.add_le_add (layers_cost h depth front _ (Nat.le_refl _))
    (front _ (Nat.le_refl _))

theorem unary_clock {P : Pred} {C : Circuit} {F : Ask} {L H : Nat}
    (h : Reduces P unary F) (mono : Up P) (bound : lengthBound C F L) (r : RowsBound C F H) :
    let alg := timedSolve C F unary L 0 0 (unaryBits L)
    Correct C alg.1 ∧ alg.2≤traceBound C.vars H (2*L+2) (4*L+2) := by
  obtain ⟨ok,fw⟩ := unary_search C h mono bound
  dsimp only
  rw [timed_solve_eq]
  refine ⟨ok,trace_cost r ?_ ?_⟩
  · intro j _
    exact width_small (2*L+1)
  exact fun j hj => Nat.le_trans (fw j hj).1 (Nat.min_le_right _ _)

end SizeGate
#print axioms SizeGate.bucket_cost
#print axioms SizeGate.timed_solve_eq
#print axioms SizeGate.trace_cost
#print axioms SizeGate.unary_clock
