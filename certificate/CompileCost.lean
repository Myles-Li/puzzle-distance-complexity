-- SPDX-License-Identifier: MIT
-- 一趟扫描插入子路，不依赖编译器自动识别重复子式。返回步表的同时返回记录访问预算。
import ActivationCost

namespace Upper.Effort
open TileCharge Units
open Physical (Pos Board Walk emb)

abbrev Path := Weave.Word Cell

-- x 为插入位置，b 为子根，a 为当前父路首格。到达停靠格后共享剩余父路。
def splice (x b : Cell) (child : Path) : Cell → Path → Meter Path
  | _,[] => ⟨(x,b)::(child ++ [(b,x)]),2*child.length+3⟩
  | a,e::rest =>
    if x = a then ⟨(x,b)::(child ++ ((b,x)::e::rest)),2*child.length+3⟩ else
      let z := splice x b child e.2 rest
      ⟨e::z.out,z.cost+2⟩

theorem splice_eq (x b : Cell) (child : Path) (a : Cell) (p : Path) :
    let z := splice x b child a p
    z.out = Weave.insert (Tree.cut x a p).1 x b child (Tree.cut x a p).2 ∧
    z.out.length = p.length+child.length+2 ∧ z.cost ≤ 2*(p.length+child.length)+3 := by
  induction p generalizing a with
  | nil => simp [splice,Weave.insert,Tree.cut]
  | cons e p ih =>
    by_cases hit : x=a
    · simp [splice,Weave.insert,Tree.cut,hit];omega
    obtain ⟨eq,len,price⟩ := ih e.2
    simp only [splice,if_neg hit,Tree.cut,Weave.insert,List.cons_append,List.length_cons]
    exact ⟨congrArg (List.cons e) eq,by omega,by omega⟩

abbrev Record := Cell × Path

def compile : Tree → Meter Record
  | .dot p => ⟨(p,[]),1⟩
  | .box m => ⟨(m.g,[(m.g,m.b),(m.b,m.a),(m.a,m.d),(m.d,m.g)]),5⟩
  | .join a b x =>
    let l := compile a
    let r := compile b
    let z := splice x r.out.1 r.out.2 l.out.1 l.out.2
    ⟨(l.out.1,z.out),l.cost+r.cost+z.cost+1⟩

theorem compile_eq (t : Tree) :
    (compile t).out = (t.root,t.word) ∧ t.word.length+2 ≤ 6*t.units.length ∧
      (compile t).cost ≤ 16*(t.units.length*t.units.length) := by
  induction t with
  | dot => exact ⟨rfl,by change 0+2 ≤ 6*1;decide,by change 1 ≤ 16*(1*1);decide⟩
  | box => exact ⟨rfl,by change 4+2 ≤ 6*1;decide,by change 5 ≤ 16*(1*1);decide⟩
  | join a b x ia ib =>
    obtain ⟨eq,len,price⟩ := splice_eq x b.root b.word a.root a.word
    have left := Nat.le_mul_of_pos_right a.units.length (root_eq b).2.2
    have right := Nat.le_mul_of_pos_right b.units.length (root_eq a).2.2
    simp only [compile,ia.1,ib.1,Tree.root,Tree.word,Tree.units,List.length_append,← eq]
    refine ⟨True.intro,by omega,?_⟩
    rw [Nat.add_mul,Nat.mul_add a.units.length,Nat.mul_add b.units.length]
    omega

variable {u : Unit} {s : Net} {n : Nat}

def drive (u : Unit) (s : Net) (β : Pos n) : Meter (List (Pos n)) :=
  let a := build u s
  let b := compile a.out
  let qs := Tree.rest (β :: route β b.out.2).reverse
  ⟨qs,a.cost+b.cost+3*b.out.2.length+5⟩

theorem drive_eq (u : Unit) (s : Net) (β : Pos n) :
    (drive u s β).out = Units.drive u s β := by
  simp only [drive,build_eq,(compile_eq _).1,Units.drive,Tree.solution,Tree.forward]

def price (N : Nat) := activationPrice N + 16*(N*N) + 18*N + 5

theorem drive_bound (pack : Packed s) (mem : u ∈ s) (reach : Reach s u.gate) (β : Pos n) :
    (drive u s β).cost ≤ price s.length := by
  have active := build_bound pack mem
  have ok := Units.build_ok pack mem reach
  obtain ⟨eq,len,fee⟩ := compile_eq (Units.build u s)
  rw [ok.length] at len fee
  simp only [drive,build_eq,eq,price]
  omega

#print axioms splice_eq
#print axioms compile_eq
#print axioms drive_eq
#print axioms drive_bound

theorem price_mono {a b : Nat} (h : a ≤ b) : price a ≤ price b := by
  have h1 := Nat.add_le_add_right h 1
  have h2 : roundPrice a ≤ roundPrice b := Nat.mul_le_mul (Nat.mul_le_mul_left 30 h1) h1
  have h3 := Nat.mul_le_mul h h2
  have h4 := Nat.mul_le_mul h h
  unfold price activationPrice
  omega

theorem price_cubic (a : Nat) : price a ≤ 60*((a+1)*(a+1)*(a+1)) := by
  unfold price activationPrice roundPrice
  rw [Nat.mul_assoc 30,Nat.mul_left_comm a 30,Nat.mul_comm a ((a+1)*(a+1)),
    Nat.mul_succ ((a+1)*(a+1)) a]
  have squares := Nat.zero_le (a*a)
  have cubes := Nat.zero_le ((a+1)*(a+1)*a)
  simp only [Nat.mul_succ (a+1) a,Nat.succ_mul a a] at *
  omega

#print axioms price_cubic

-- MARKER
end Upper.Effort
