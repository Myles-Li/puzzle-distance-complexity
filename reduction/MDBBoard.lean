-- SPDX-License-Identifier: MIT
import MDBKeys
import MDBVerify
/-!
从布线表得到稀疏牌表，再逐一写出标准牌号与真盘位置。空格的格子单独输出。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid MDGrid.Tables Belt.Reversed
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def line (a b : Cell) : List Cell → Bill Stock
  | [] => ⟨[(b,a)],1⟩
  | x::l =>
    let r := line x b l
    ⟨(x,a)::r.val,r.time+1⟩

theorem line_ok (a b : Cell) (l : List Cell) :
    (line a b l).val=roadTiles a l b ∧ (line a b l).time=l.length+1 := by
  induction l generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih => simp only [line,roadTiles,(ih x).1,(ih x).2,List.length_cons,and_self]

def part (b : Data N) : Units T C (Crossing N) → Bill Stock
  | .inl g => (fixture N b g).bind (fun m =>
    Bill.each (fun t => Bill.one (m.pair t)) (piece N.guard g).tiles)
  | .inr i => (post N b i).bind (fun p =>
    (post N b p.2.2.2).bind (fun q => line p.2.1 q.1 p.2.2.1))

theorem part_ok (i : Units T C (Crossing N)) :
    (part N (spec N) i).val=(depot (layout N) N.guard (fixtures N) i).tiles ∧
    (part N (spec N) i).time≤3*size N+20 ∧
    (part N (spec N) i).val.length≤size N+8 := by
  rcases i with g|i
  · have short : (piece N.guard g).tiles.length ≤ 8 := by
      rcases g with t|(_|_)
      · simp only [piece]; split <;> decide
      · exact (by decide : 4≤8)
      exact (by decide : 6≤8)
    have cost := (fixture_ok N g).2
    simp only [part,Bill.bind]
    rw [(fixture_ok N g).1,Bill.each_val,List.length_map,
      Bill.each_uniform (fun t => Bill.one ((fixtures N g).pair t))
        (piece N.guard g).tiles 1 (fun _ _ => rfl)]
    exact ⟨rfl,by omega,by omega⟩
  have cur := (post_ok N i).2
  have nxt := (post_ok N ((split N).next i)).2
  have sz := mid_short N i
  simp only [part,Bill.bind,(post_ok N _).1,(line_ok _ _ _).1,(line_ok _ _ _).2,
    road_length]
  exact ⟨rfl,by omega,by omega⟩

theorem gather_pack {I A : Type} (f : I → Bill (List A)) (g : I → List A)
    (eq : ∀ i,(f i).val=g i) (l : List I) : (Bill.gather f l).val=pack g l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [Bill.gather,pack,eq,ih]

def sparse (b : Data N) : Bill Stock :=
  let r := (keys N b).bind (Bill.gather (part N b))
  ⟨shell r.val,r.time+2⟩

theorem sparse_ok :
    (sparse N (spec N)).val=printing N ∧
    (sparse N (spec N)).time≤110*((size N+1)*(size N+1)) := by
  have h := Bill.gather_time (part N (spec N)) (units N).seq (3*size N+20) (size N+8)
    (fun i _ => (part_ok N i).2.1) (fun i _ => (part_ok N i).2.2)
  have k := keys_ok N
  simp only [sparse,Bill.bind,k.1]
  constructor
  · rw [gather_pack _ (fun i => (depot (layout N) N.guard (fixtures N) i).tiles)
      (fun i => (part_ok N i).1)]
    rfl
  have m := Nat.mul_le_mul_left (3*size N+20+2*(size N+8)+2) (keys_short N)
  rw [Nat.add_mul,Nat.mul_succ,Nat.one_mul]
  simp only [Nat.add_mul,Nat.mul_assoc] at m h
  have nonneg := Nat.zero_le (size N * size N)
  omega


def findTile (z : Cell) : Stock → Bill Cell
  | [] => ⟨z,1⟩
  | (x,y)::s =>
    if y=z then ⟨x,1⟩ else
      let v := findTile z s
      ⟨v.val,v.time+1⟩

theorem findTile_ok (z : Cell) (s : Stock) :
    (findTile z s).val=locate s z ∧ (findTile z s).time≤s.length+1 := by
  induction s with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons t s ih =>
    obtain ⟨x,y⟩ := t
    rw [findTile,locate,List.length_cons]
    split <;> dsimp only
    · exact ⟨rfl,by omega⟩
    exact ⟨ih.1,by omega⟩

abbrev Sheet (n : Nat) := List (Number n × Cell) × Cell

def entries (n : Nat) (X : Normal n) : Sheet n :=
  ((Geo.labels n).map (fun i => (i,X.1 i)),X.2)

def put (n : Nat) (s : Stock) (i : Number n) : Bill (Number n × Cell) :=
  let row := findTile (MDJoin.home n i) s
  ⟨(i,turn n row.val),row.time+2⟩

def full (n : Nat) (s : Stock) : Bill (Sheet n) :=
  let r := (Test.labels n).bind (Bill.each (put n s))
  ⟨(r.val,((n:Int),(n:Int))),r.time+1⟩

theorem full_ok (n : Nat) (s : Stock) :
    (full n s).val=entries n (board n s) ∧
    (full n s).time≤(s.length+5)*(n*n-1)+4 := by
  have a := Bill.each_time (put n s) (Geo.labels n) (s.length+3)
    (fun i _ => Nat.add_le_add_right (findTile_ok (MDJoin.home n i) s).2 2)
  rw [Geo.labels,Belt.index_size] at a
  simp only [full,Bill.bind,(Test.labels_ok _).1,(Test.labels_ok _).2]
  constructor
  · simp only [Bill.each_val,put,(findTile_ok _ _).1]
    rfl
  rw [Geo.labels]
  simp only [Nat.add_mul] at a ⊢
  omega

def book (b : Data N) : Bill (Sheet (layout N).n) :=
  (sparse N b).bind (full (layout N).n)

theorem book_ok :
    let n := (layout N).n
    (book N (spec N)).val=entries n (board n (printing N)) ∧
    (book N (spec N)).time≤120*((n*n+1)*(n*n+1)) := by
  let n := (layout N).n
  have m : size N≤n*n := by have := (area N).1; dsimp only [n]; omega
  have A := Nat.mul_le_mul (Nat.add_le_add_right m 1) (Nat.add_le_add_right m 1)
  have B := Nat.mul_le_mul (Nat.add_le_add_right (Nat.le_trans (stock_length N) m) 5)
    (Nat.sub_le (n*n) 1)
  have r := sparse_ok N
  have f := full_ok n (printing N)
  simp only [book,Bill.bind,r.1]
  refine ⟨f.1,?_⟩
  change _ + (full n (printing N)).time + 1 ≤ 120*((n*n+1)*(n*n+1))
  have aa := Nat.le_trans r.2 (Nat.mul_le_mul_left 110 A)
  have bb := Nat.le_trans f.2 (Nat.add_le_add_right B 4)
  simp only [Nat.add_mul,Nat.mul_succ,Nat.one_mul] at aa bb ⊢
  have nonneg := Nat.zero_le ((n*n)*(n*n))
  have ne := Nat.zero_le (n*n)
  omega

#print axioms sparse_ok
#print axioms book_ok


end MDBudget.Output
