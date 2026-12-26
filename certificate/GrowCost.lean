-- SPDX-License-Identifier: MIT
-- 洪泛的实际带计数程序。每次候选测试都逐项扫描旧格表与合法点表。
-- 三类起点由坐标常量刻画，避免把任意判定器当作常数时间子程序。
import LookupCost

namespace Upper.Effort
open TileCharge Pipe Lattice
open Stair (exitPos mainSide)

inductive Origin where
  | middle (d : Int) (n : Nat)
  | side (R : Int)
  | lone (p : Cell)

def Origin.socket : Origin → Cell → Side → Bool
  | .middle a m,p,d => decide ((p = exitPos a m false ∧ d = mainSide false) ∨
                               (p = exitPos a m true ∧ d = mainSide true))
  | .side R,p,d => decide (p = (12*R+16,0) ∧ d = .east)
  | .lone _,_,_ => false

def options (xs : List Cell) (s : Origin) : Data :=
  let b := Data.mk (fun x => decide (x ∈ xs)) s.socket xs
  match s with
  | .lone p => b.without p
  | _ => b

theorem options_list (xs : List Cell) (s : Origin) : (options xs s).list = xs := by
  cases s <;> rfl

def occurs (xs : List Cell) (p : Cell) := someTrue (fun q => ⟨decide (p=q),1⟩) xs

theorem occurs_eq (xs : List Cell) (p : Cell) : (occurs xs p).out = decide (p ∈ xs) := by
  rw [occurs,someTrue_eq (fun q => ⟨decide (p=q),1⟩) (fun q => decide (p=q)) (fun _ => rfl)]
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    by_cases eq : p=q
    · subst q; simp
    simp [List.any,eq,ih]

theorem occurs_bound (xs : List Cell) (p : Cell) : (occurs xs p).cost ≤ xs.length := by
  have h : (occurs xs p).cost ≤ xs.length*1 :=
    someTrue_bound (f := fun q => ⟨decide (p=q),1⟩) (fun _ => Nat.le_refl _) _
  rwa [Nat.mul_one] at h

def usable (xs : List Cell) (s : Origin) (p : Cell) : Meter Bool :=
  let a := occurs xs p
  match s with
  | .lone q => ⟨a.out && decide (p ≠ q),a.cost+1⟩
  | _ => a

def socket (xs : List Cell) (s : Origin) (p : Cell) (d : Side) : Meter Bool :=
  match s with
  | .lone q =>
    let a := occurs xs (step p d)
    ⟨decide (p=q) && a.out && decide (step p d ≠ q),a.cost+2⟩
  | _ => ⟨s.socket p d,4⟩

def check (xs : List Cell) (s : Origin) (seen : List Cell) (e : Edge) : Meter Bool :=
  let p := step e.1 e.2.opp
  let a := socket xs s p e.2
  let b := occurs seen p
  let c := usable xs s e.1
  let d := occurs seen e.1
  ⟨(a.out || b.out) && c.out && !d.out,a.cost+b.cost+c.cost+d.cost+3⟩

theorem check_eq (xs : List Cell) (s : Origin) (seen : List Cell) (e : Edge) :
    (check xs s seen e).out = (options xs s).works seen e := by
  cases s <;> simp [check,socket,usable,occurs_eq,options,Data.works,Data.without]

theorem check_bound (xs : List Cell) (s : Origin) (seen : List Cell) (e : Edge) :
    (check xs s seen e).cost ≤ 2*xs.length+2*seen.length+8 := by
  let p := step e.1 e.2.opp
  have a : (socket xs s p e.2).cost ≤ xs.length+4 := by
    have u := occurs_bound xs (step p e.2)
    cases s <;> simp only [socket] <;> omega
  have c : (usable xs s e.1).cost ≤ xs.length+1 := by
    have u := occurs_bound xs e.1
    cases s <;> simp only [usable] <;> omega
  have b := occurs_bound seen p
  have d := occurs_bound seen e.1
  dsimp only [p] at a b
  simp only [check]
  omega

def spread (xs : List Cell) (s : Origin) : Nat → Mosaic → List Cell → Meter Mosaic
  | 0,a,_ => ⟨a,1⟩
  | k+1,a,seen =>
    let trial := pick (check xs s seen) (proposals xs)
    match trial.out with
    | none => ⟨a,trial.cost+5*xs.length+2⟩
    | some (q,d) =>
      let m := spread xs s k (.glue a (.grid q) (step q d.opp) q d) (q::seen)
      ⟨m.out,trial.cost+5*xs.length+4+m.cost⟩

theorem spread_eq (xs : List Cell) (s : Origin) (k : Nat) (a : Mosaic) (seen : List Cell) :
    (spread xs s k a seen).out = (options xs s).extend k a seen := by
  induction k generalizing a seen with
  | zero => rfl
  | succ k ih =>
    simp only [spread,Data.extend,Data.next,options_list,pick_eq _ _ (check_eq xs s seen)]
    cases Scan.pick ((options xs s).works seen) (proposals xs) with
    | none => rfl
    | some e =>
      obtain ⟨q,d⟩ := e
      exact ih _ _

#print axioms check_eq
#print axioms check_bound
#print axioms spread_eq

def passPrice (N : Nat) := (4*N+9)*(4*N) + 5*N + 5

theorem spread_bound (xs : List Cell) (s : Origin) (k : Nat) (a : Mosaic) (seen : List Cell)
    {N : Nat} (room : xs.length ≤ N) (cap : seen.length+k ≤ N) :
    (spread xs s k a seen).cost ≤ k*passPrice N + 1 := by
  induction k generalizing a seen with
  | zero => simp [spread]
  | succ k ih =>
    have unit (e : Edge) : (check xs s seen e).cost ≤ 4*N+8 :=
      Nat.le_trans (check_bound _ _ _ _) (by omega)
    have trials := pick_bound (f := check xs s seen) unit (proposals xs)
    rw [proposals_length,show 4*N+8+1=4*N+9 by omega] at trials
    have budget : (pick (check xs s seen) (proposals xs)).cost + 5*xs.length + 4 ≤
        passPrice N := by
      have short := Nat.mul_le_mul_left (4*N+9) (Nat.mul_le_mul_left 4 room)
      unfold passPrice
      omega
    rw [Nat.succ_mul]
    simp only [spread]
    cases (pick (check xs s seen) (proposals xs)).out with
    | none =>
      have := Nat.zero_le (k*passPrice N)
      simp only
      omega
    | some e =>
      obtain ⟨q,d⟩ := e
      have := ih (.glue a (.grid q) (step q d.opp) q d) (q::seen) (by simp;omega)
      simp only
      omega

structure Task where
  list : List Cell
  src : Origin
  seed : Mosaic

def Task.run (t : Task) : Meter Mosaic :=
  let size := t.list.length
  let a := spread t.list t.src size t.seed []
  ⟨a.out,a.cost+size+1⟩

theorem Task.eq (t : Task) : t.run.out = (options t.list t.src).grow t.seed := by
  simp only [run,spread_eq,Data.grow,options_list]

theorem Task.bound (t : Task) {N : Nat} (le : t.list.length ≤ N) :
    t.run.cost ≤ t.list.length*(passPrice N+1)+2 := by
  have cap := spread_bound t.list t.src t.list.length t.seed [] le (by simpa)
  simp only [run,Nat.mul_succ]
  omega

#print axioms spread_bound
#print axioms Task.eq
#print axioms Task.bound

-- MARKER
end Upper.Effort
