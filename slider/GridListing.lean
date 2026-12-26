-- SPDX-License-Identifier: MIT
import GridPress

/-!
给定已印刷微块表，在顺序存取模型上调出每个格号的双端标签。
两次完整度量分别包括坐标表生成、两张棋盘的各格检索和最终抄录。
-/
namespace Grid.StaticPrint
open TileCharge Physical PuzzleLogic Upper.Effort
variable {n : Nat}

def numbers : (n : Nat) → Meter (List (Fin n))
  | 0 => ⟨[],1⟩
  | k+1 =>
    let a := numbers k
    ⟨0 :: a.out.map Fin.succ,a.cost+4*a.out.length+4⟩

theorem numbers_eq (n : Nat) :
    (numbers n).out = indices n ∧ (numbers n).cost ≤ 2*n*n+2*n+1 := by
  induction n with
  | zero => exact ⟨rfl,Nat.le_refl _⟩
  | succ k ih =>
    simp only [numbers,indices,ih.1,indices_length]
    refine ⟨True.intro,?_⟩
    have := ih.2
    rw [Nat.mul_succ 2,Nat.mul_succ,Nat.add_mul]
    omega

def square (ys : List (Fin n)) : List (Fin n) → Meter (List (Pos n))
  | [] => ⟨[],1⟩
  | i::xs =>
    let t := square ys xs
    ⟨ys.map (fun j => (i,j)) ++ t.out,t.cost+6*ys.length+4⟩

theorem square_eq (ys xs : List (Fin n)) :
    (square ys xs).out = xs.bind (fun i => ys.map (fun j => (i,j))) ∧
    (square ys xs).cost = (6*ys.length+4)*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,by simp [square]⟩
  | cons i xs ih =>
    simp only [square,ih.1,ih.2,List.length_cons,Nat.mul_succ]
    exact ⟨rfl,by omega⟩

def enumerate (n : Nat) : Meter (List (Pos n)) :=
  let a := numbers n
  let d := square a.out a.out
  ⟨d.out,a.cost+d.cost⟩

theorem enumerate_eq (n : Nat) :
    (enumerate n).out = locations n ∧ (enumerate n).cost ≤ 8*(n*n)+6*n+2 := by
  obtain ⟨num,cost⟩ := numbers_eq n
  simp only [enumerate,num,(square_eq _ _).1,(square_eq _ _).2,indices_length,
    Nat.add_mul,Nat.mul_assoc]
  rw [Nat.mul_assoc] at cost
  exact ⟨rfl,by omega⟩

def query (x : Cell) : List Mark → Meter Cell
  | [] => ⟨x,1⟩
  | m::ms =>
    if x ∈ m.labels then ⟨letter m x,10⟩ else
      let t := query x ms
      ⟨t.out,t.cost+5⟩

theorem query_eq (x : Cell) (ms : List Mark) :
    (query x ms).out = readCell ms x ∧ (query x ms).cost ≤ 5*ms.length+5 := by
  induction ms with
  | nil => exact ⟨rfl,by change 1 ≤ 5; decide⟩
  | cons m ms ih =>
    by_cases hit : x ∈ m.labels
    · simp [query,hit,readCell,lookup]; omega
    simp only [query,if_neg hit,readCell,lookup,List.length_cons]
    exact ⟨ih.1,by have := ih.2; omega⟩

def showAt (β : Pos n) (ms : List Mark) (p : Pos n) : Meter (Pos n) :=
  let u := query (emb (turn p)) ms
  ⟨turn (Upper.index β u.out),u.cost+16⟩

theorem showAt_eq (β : Pos n) (ms : List Mark) (p : Pos n) :
    (showAt β ms p).out = transform (board β ms) p ∧
    (showAt β ms p).cost ≤ 5*ms.length+21 := by
  obtain ⟨eq,cost⟩ := query_eq (emb (turn p)) ms
  simp only [showAt,eq]
  exact ⟨rfl,by omega⟩

#print axioms numbers_eq
#print axioms square_eq
#print axioms enumerate_eq
#print axioms query_eq
#print axioms showAt_eq

def rows (β : Pos n) (l r : List Mark) :
    List (Pos n) → Meter (List (Pos n × Pos n × Pos n))
  | [] => ⟨[],1⟩
  | p::ps =>
    let a := showAt β l p
    let b := showAt β r p
    let t := rows β l r ps
    ⟨(p,a.out,b.out)::t.out,a.cost+b.cost+t.cost+4⟩

theorem rows_eq (β : Pos n) (l r : List Mark) (ps : List (Pos n)) :
    (rows β l r ps).out = Offer.format (transform (board β l)) (transform (board β r)) ps ∧
    (rows β l r ps).cost ≤ (5*l.length+5*r.length+46)*ps.length+1 := by
  induction ps with
  | nil => exact ⟨rfl,by simp [rows]⟩
  | cons p ps ih =>
    obtain ⟨a,A⟩ := showAt_eq β l p
    obtain ⟨b,B⟩ := showAt_eq β r p
    simp only [rows,a,b,ih.1,List.length_cons,Nat.mul_succ]
    exact ⟨rfl,by have := ih.2; omega⟩

def Batch.print (t : Batch) : Meter Offer :=
  let l := engrave false t.plates
  let r := engrave true t.plates
  let ps := enumerate t.n
  let q := rows t.origin l.out r.out ps.out
  ⟨⟨t.n,turn t.origin,6*l.out.length+t.offset,q.out⟩,
    l.cost+r.cost+ps.cost+q.cost+l.out.length+10⟩

theorem Batch.print_eq (t : Batch) : t.print.out = t.record := by
  have a := engraved false t.plates
  have b := engraved true t.plates
  simp only [Batch.print,a.2.1,a.1,b.1,(enumerate_eq _).1,(rows_eq _ _ _ _).1]
  rw [show ((roll false t.plates).length) = content t.plates from
    (congrArg List.length a.1.symm).trans a.2.1]
  rfl

def printBudget (n : Nat) := (3*(n*n)+69)*(n*n)+6*n+15

theorem Batch.print_bound (t : Batch) (small : t.plates.length ≤ content t.plates)
    (bound : 4*content t.plates ≤ t.n*t.n) : t.print.cost ≤ printBudget t.n := by
  let a := engrave false t.plates
  let b := engrave true t.plates
  obtain ⟨la,ca⟩ := t.price_limit small bound false
  obtain ⟨lb,cb⟩ := t.price_limit small bound true
  have lim : 5*a.out.length+5*b.out.length+46 ≤ 3*(t.n*t.n)+46 := by
    dsimp only [a,b]; omega
  have q := (rows_eq t.origin a.out b.out (locations t.n)).2
  rw [positions] at q
  have cmp := Nat.mul_le_mul_right (t.n*t.n) lim
  simp only [Nat.add_mul (3*(t.n*t.n)),Nat.mul_assoc] at cmp
  have pos := enumerate_eq t.n
  simp only [Batch.print,pos.1,printBudget,Nat.add_mul (3*(t.n*t.n)),Nat.mul_assoc]
  dsimp only [a,b] at q cmp
  omega

#print axioms rows_eq
#print axioms Batch.print_eq
#print axioms Batch.print_bound

end Grid.StaticPrint
