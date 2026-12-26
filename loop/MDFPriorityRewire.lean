-- SPDX-License-Identifier: MIT
-- 每条连线仅检查端口标签和测试极性。禁止在运行时展开语义网络。
import MDFPriorityExtras
namespace MDBudget.Priority
open MDFlow MDScene DirectedTRVB Port
open MDFlow.Priority (Selector Tests New Pin mark embed extend undo pre post wire inv)
open MDBudget.Input (mapB map_ok doubleB double_ok unionB union_ok)
variable {V C : Type}

def entry (neg : C → Bool) : New V C → New V C
  | .tap (.inr s) i => if neg s.1 then mark s i false else tap (.inr s) i
  | .clock (.inr (s,i)) false => if neg s.1 then tap (.inr s) i else mark s i false
  | p => p

def leave (neg : C → Bool) : New V C → New V C
  | .back (.inr s) => mark s true (neg s.1)
  | .tap (.inr s) i => if neg s.1 then tap (.inr s) i else mark s i true
  | .clock (.inr (s,i)) b =>
    if neg s.1=b then
      if i then mark s false b else back (.inr s)
    else if neg s.1 then mark s i b else tap (.inr s) i
  | p => p

def permute (neg : C → Bool) (z : Pin V C × Pin V C) :=
  (z.1.map (leave neg),z.2.map (entry neg))

theorem conjugate (S : Schema V C) (p q : Pin V C) :
    permute S.neg (p,q)=(p.map (undo S),q.map (pre S)) := by
  have e : entry S.neg=pre S := by
    funext t
    rcases t with ⟨_|_,_⟩|⟨_⟩|⟨_|_,_|_⟩ <;> rfl
  have l : leave S.neg=undo S := by
    funext t
    rcases t with ⟨_|_,_⟩|⟨_|_⟩|⟨_|_,_⟩ <;> rfl
  rw [permute,e,l]

variable {S : Schema V C} [DecidableEq V] [DecidableEq C]
variable {a : Source.Data (Gate V C) C}

theorem permute_ok (u : Source.Ready S.net [] a) (p q : Pin V C) :
    (p,q)∈(expand a).map (permute S.neg) ↔ wire S p=q := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,m,g⟩ := List.mem_map.mp h
    rw [conjugate] at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
    rw [wire,(inv S _).2.1,(ext_edge u i j).mp m]
  · intro h
    let x := p.map (post S)
    exact List.mem_map.mpr ⟨(x,extend S.net.wire x),ext_hit u x,by
      rw [conjugate]
      exact Prod.ext (inv S p).2.2 h⟩

def clockList (xs : List C) :=
  unionB (.one xs) (doubleB (doubleB (.one xs)))

theorem clock_ok (c : Enum C) :
    (clockList c.seq).val=(union c (double (double c))).seq ∧
    (clockList c.seq).time≤26*c.seq.length+10 := by
  obtain ⟨p,q⟩ := double_ok (.one c.seq) c rfl
  obtain ⟨r,t⟩ := double_ok _ _ p
  obtain ⟨x,y⟩ := union_ok (.one c.seq) _ c _ rfl r
  rw [double_size] at t
  rw [double_size,double_size] at y
  dsimp only [Bill.one] at q t y
  dsimp only [clockList,Bill.one]
  rw [y]
  exact ⟨x,by omega⟩

def rewire (d : Source.Data (Gate V C) C) (neg : C → Bool) :
    Bill (Source.Data (Gate V C) (Tests C)) :=
  let e := expansion d
  let p := mapB (permute neg) e.val
  let t := clockList d.clocks
  ⟨⟨d.taps,t.val,d.guard,p.val,[]⟩,e.time+p.time+t.time+1⟩

def overhead (w c : Nat) := 5*w+53*c+16

theorem rewired (u : Source.Ready S.net [] a) :
    Source.Ready (MDFlow.Priority.net S) [] (rewire a S.neg).val ∧
    (rewire a S.neg).time≤overhead (Source.width S.net) S.tests.seq.length := by
  have c : a.clocks=S.tests.seq := u.c
  obtain ⟨b,k⟩ := expansion_ok u
  obtain ⟨p,q⟩ := clock_ok S.tests
  dsimp only [rewire]
  rw [(map_ok _ _).1,(map_ok _ _).2,b,c,p,ext_len u,overhead]
  refine ⟨⟨u.t,rfl,u.g,permute_ok u,?_,rfl⟩,by omega⟩
  obtain ⟨j,t⟩ := MDFlow.Priority.sizes S
  dsimp only [Source.width]
  rw [List.length_map,ext_len u,j,t]
  change 3*S.taps.seq.length+2*S.tests.seq.length+1+8*S.tests.seq.length=_
  omega

#print axioms rewired
end MDBudget.Priority
