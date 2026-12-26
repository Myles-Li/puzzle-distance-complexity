-- SPDX-License-Identifier: MIT
-- 逐牌曼哈顿总和按门、根口及直达段拆分。枚举来自实际安装的单位表。
import MDCallInstalled
namespace MDCalls
open MDScene MDFlow MDVisit MDJoin MDGrid OptimalSearch DirectedTRVB
variable {A B : Type}

theorem stock_append (a b : Stock) : amount (a++b)=amount a+amount b := by
  induction a with
  | nil => simp [amount]
  | cons p a ih =>
    obtain ⟨x,z⟩ := p
    change md x z+amount (a++b)=(md x z+amount a)+amount b
    rw [ih,Nat.add_assoc]

theorem stock_pack (f : A → Stock) (l : List A) :
    amount (pack f l)=total (l.map (fun a => amount (f a))) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pack,stock_append,ih];rfl

theorem stock_total (D : Dock A) :
    amount D.base=total (D.ids.map (fun i => amount (D.part i).tiles)) :=
  stock_pack D.init D.ids

theorem sum_pair (x y : List Nat) : total (x++y)=total x+total y := by
  induction x with
  | nil => simp [total]
  | cons a l ih => rw [List.cons_append,total,ih,total,Nat.add_assoc]

theorem total_union (a : Enum A) (b : Enum B) (f : Sum A B → Nat) :
    total ((union a b).seq.map f) =
    total (a.seq.map (fun i => f (.inl i))) + total (b.seq.map (fun i => f (.inr i))) := by
  unfold union
  simp only [List.map_append,List.map_map,sum_pair,Function.comp_def]

theorem total_const (l : List A) (f : A → Nat) (k : Nat) (all : ∀ a,f a=k) :
    total (l.map f)=k*l.length := by
  induction l with
  | nil => simp [total]
  | cons a l ih => rw [List.map_cons,total,all,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

variable {T C X : Type} [DecidableEq T]

def wires (N : MDFlow.Net T C) (e : Enum X) : Enum (Wide T C X) :=
  optional (union (portEnum N.taps N.clocks) (double e))

def sections (N : MDFlow.Net T C) (e : Enum X) : Enum (Node T C X) :=
  union N.taps (union N.clocks e)

theorem gate_sum (N : MDFlow.Net T C) (e : Enum X) (mounts : Node T C X → Mount) :
    total ((sections N e).seq.map (fun i => amount (mounted N.guard mounts i).tiles)) =
      8*N.taps.seq.length + 4*N.clocks.seq.length + 8*e.seq.length := by
  rw [sections,total_union,total_union]
  rw [total_const N.taps.seq _ 8 (fun i => mass N.guard mounts (.inl i)),
    total_const N.clocks.seq _ 4 (fun i => mass N.guard mounts (.inr (.inl i))),
    total_const e.seq _ 8 (fun i => mass N.guard mounts (.inr (.inr i)))]
  omega

theorem road_sum {N : MDFlow.Net T C} {s : Split N.wire X} {L : Layout s}
    (e : Enum X) (r : Ready L) :
    total ((wires N e).seq.map (fun i =>
      amount (road (L.outp i) (L.mid i) (L.inp (s.next i))).tiles)) =
      total ((wires N e).seq.map (fun i => (L.mid i).length+1)) := by
  apply congrArg total
  exact map_eq (fun i _ => road_amount (r.link i))

theorem figure_amount {N : MDFlow.Net T C} {s : Split N.wire X} {L : Layout s}
    {mounts : Node T C X → Mount} (e : Enum X) (r : Ready L)
    (h : Installed L N.guard mounts) :
    amount (shell (figure (union (sections N e) (wires N e)) r h).base) =
      8*N.taps.seq.length + 4*N.clocks.seq.length + 8*e.seq.length +
        total ((wires N e).seq.map (fun i => (L.mid i).length+1)) + 2 := by
  rw [shell_amount,stock_total]
  change total ((union (sections N e) (wires N e)).seq.map
    (fun u => amount (depot L N.guard mounts u).tiles))+2=_
  rw [total_union]
  simp only [depot]
  rw [gate_sum N e mounts,road_sum (N:=N) e r]

theorem printing_amount [DecidableEq C] (N : MDFlow.Net T C) :
    amount (printing N) =
      8*N.taps.seq.length + 4*N.clocks.seq.length + 8*(crossings N).seq.length +
        total ((wires N (crossings N)).seq.map (fun i => ((layout N).mid i).length+1)) + 2 :=
  figure_amount (N:=N) (crossings N) (ready N) (installed N)

#print axioms stock_total
#print axioms gate_sum
#print axioms road_sum
#print axioms figure_amount
#print axioms printing_amount

-- MARKER
end MDCalls
