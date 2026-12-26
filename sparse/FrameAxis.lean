-- 每个大箱轴段插入四条线。被保留的普通点在各期之间每轴位移至多四。
import sparse.FrameInsert
namespace Rated
open SharedGrid Freight
open SharedLine (total total_const total_mono)
variable {k b i j r x t u : Nat}

structure Axis (k b : Nat) where
  wire : Nat → Nat → Nat
  size : 10≤b
  apart : ∀ r, SeparateRows 4 (wire r)
  distinct : ∀ r, Sep 4 (wire r)
  away : ∀ r i, i<4 → wire r i + 6 ≤ b

def startRow (a : Axis k b) (r t : Nat) := block b r (a.wire r t)
noncomputable def rows (a : Axis k b) (r : Nat) := rails (a.wire r) (a.apart r)
noncomputable def place (a : Axis k b) (i : Nat) :=
  block b (i/(b-4)) (plugged (rows a (i/(b-4))) (i%(b-4)))

theorem Axis.positive (a : Axis k b) : 0<b-4 := by have := a.size;omega

theorem all_hit (a : Axis k b) (r : Nat) (high : b-5≤i) :
    total i (fun j => if (rows a r).hit j then 1 else 0) = 4 := by
  apply Nat.le_antisymm ((rows a r).totalHits i)
  let v := fun j => if (rows a r).hit j then 1 else 0
  have eq : total 4 (fun j => v (a.wire r j)) = 4 := by
    refine Eq.trans (SharedLine.total_change _ (g:=fun _ => 1) ?_) (by rw [total_const,Nat.mul_one])
    intro j hj
    have e : (rows a r).hit (a.wire r j)=true := (on_mask _).mpr ⟨_,hj,rfl⟩
    exact if_pos e
  have low := inc_total (a.distinct r) (M:=i) (g:=id) (fun j hj =>
    ⟨a.wire r j,by have := a.away r j hj;omega,rfl⟩) v
  rw [eq] at low
  exact low

theorem Axis.last (a : Axis k b) (r : Nat) :
    plugged (rows a r) (b-5)=b-1 := by
  have near := (rows a r).near (b-5)
  have x := (rows a r).count (b-5)
  rw [all_hit a r near.1] at x
  have := a.size;omega

theorem Axis.plug (a : Axis k b) (r : Nat) (ix : i<b-4) :
    plugged (rows a r) i < b := by have := (rows a r).near i;omega

theorem Axis.here (a : Axis k b) (r : Nat) (ix : i<b-4) :
    place a (block (b-4) r i) = block b r (plugged (rows a r) i) := by
  rw [place,bdiv ix,bmod ix]

theorem Axis.index (a : Axis k b) (i : Nat) :
    place a i / b=i/(b-4) ∧ place a i % b=plugged (rows a (i/(b-4))) (i%(b-4)) := by
  have p := a.plug (i/(b-4)) (Nat.mod_lt i a.positive)
  rw [place,bdiv p,bmod p]
  exact ⟨rfl,rfl⟩

theorem Axis.inside (a : Axis k b) (ix : i<k*(b-4)) : place a i<k*b := by
  exact bgrow ((Nat.div_lt_iff_lt_mul a.positive).mpr ix)
    (a.plug _ (Nat.mod_lt _ a.positive))

theorem Axis.w_inside (a : Axis k b) (rk : r<k) (t4 : t<4) : startRow a r t<k*b :=
  bgrow rk (show a.wire r t<b by have := a.away r t t4;omega)

theorem Axis.inject (a : Axis k b) (eq : place a i=place a j) : i=j := by
  have p := congrArg (fun z => z/b) eq
  have q := congrArg (fun z => z%b) eq
  dsimp only at p q
  rw [(a.index i).1,(a.index j).1] at p
  rw [(a.index i).2,(a.index j).2,p] at q
  have e := (rows a (j/(b-4))).inject q
  have u := bmake i (b-4)
  rw [p,e,bmake] at u
  exact u.symm

theorem Axis.avoid (a : Axis k b) (i r : Nat) (t4 : t<4) : place a i≠startRow a r t := by
  intro eq
  have p := congrArg (fun z => z/b) eq
  have q := congrArg (fun z => z%b) eq
  dsimp only [startRow] at p q
  have f := a.away r t t4
  rw [(a.index i).1,bdiv (show a.wire r t<b by omega)] at p
  rw [(a.index i).2,bmod (show a.wire r t<b by omega),p] at q
  exact not_wire (a.apart r) _ t4 q

theorem Axis.wire_unique (a : Axis k b) (t4 : t<4) (u4 : u<4)
    (eq : startRow a i t=startRow a j u) : i=j ∧ t=u := by
  have p := congrArg (fun z => z/b) eq
  have q := congrArg (fun z => z%b) eq
  dsimp only [startRow] at p q
  have it : a.wire i t<b := by have := a.away i t t4;omega
  have ju : a.wire j u<b := by have := a.away j u u4;omega
  rw [bdiv it,bdiv ju] at p
  rw [bmod it,bmod ju,p] at q
  exact ⟨p,a.distinct _ _ _ t4 u4 q⟩

theorem Axis.drift (a c : Axis k b) (i : Nat) :
    place a i≤place c i+4 := by
  unfold place block
  have u := (rows a (i/(b-4))).near (i%(b-4))
  have v := (rows c (i/(b-4))).near (i%(b-4))
  omega

theorem Axis.step (a : Axis k b) (i : Nat) :
    place a (i+1)=place a i+1 ∨
      (place a (i+1)=place a i+2 ∧ ∃ t, t<4 ∧ startRow a (i/(b-4)) t=place a i+1) := by
  let d := b-4
  let r := i/d
  let j := i%d
  have small : j<d := Nat.mod_lt i a.positive
  have here : block d r j=i := bmake _ _
  have now : place a i=block b r (plugged (rows a r) j) := by
    exact (congrArg (place a) here.symm).trans (a.here _ small)
  rw [now]
  by_cases endS : j+1=d
  · left
    have last : j=b-5 := by dsimp only [d] at endS;omega
    have add : i+1=block d (r+1) 0 := by
      rw [bstep,←endS]
      unfold block at here ⊢
      rw [endS];omega
    rw [add,a.here _ a.positive,last,a.last]
    simp only [plugged,block,Nat.succ_mul]
    have := a.size
    omega
  have next : i+1=block d r (j+1) := by unfold block at here ⊢;omega
  rw [next,a.here _ (show j+1<d by omega)]
  rcases Rail_step (rows a r) j with ⟨_,eq⟩|⟨hit,eq⟩
  · left;rw [eq];unfold block;omega
  right
  obtain ⟨t,t4,on⟩ := (on_mask _).mp hit
  refine ⟨?_,t,t4,?_⟩
  · rw [eq];unfold block;omega
  change startRow a r t=_
  rw [startRow,on];unfold block;omega

#print axioms Axis.step
#print axioms Axis.drift
end Rated

namespace Rated
open SharedGrid Freight
open SharedLine (total total_const total_mono)
variable {k b i j r x t u : Nat}

theorem Axis.stretch (a : Axis k b) (ij : i≤j) :
    place a i + (j-i) ≤ place a j ∧ place a j≤place a i + 2*(j-i) := by
  induction j with
  | zero =>
    rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];omega
    have h := ih (by omega)
    rcases a.step j with p|⟨p,_⟩ <;>omega

theorem Axis.endValue (a : Axis k b) : place a (k*(b-4))=k*b := by
  have eq : k*(b-4)=block (b-4) k 0 := by rw [block,Nat.add_zero,Nat.mul_comm]
  rw [eq,a.here _ a.positive]
  simp only [plugged,block,Nat.add_zero]

theorem Axis.skips (a : Axis k b) :
    total (k*(b-4)) (fun j => if place a (j+1)=place a j+1 then 0 else 1) = 4*k := by
  have sweep (i) : total i (fun j => if place a (j+1)=place a j+1 then 0 else 1)+i=place a i := by
    induction i with
    | zero => simp [total,place,block,plugged]
    | succ i ih =>
      have e := a.step i
      rw [total]
      split <;> omega
  have s := sweep (k*(b-4))
  rw [a.endValue] at s
  have w : k*(b-4)+k*4=k*b := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (show 4≤b by have := a.size;omega)]
  omega

#print axioms Axis.skips
end Rated
