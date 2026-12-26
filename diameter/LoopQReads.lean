-- SPDX-License-Identifier: MIT
-- 把列比较和顶点比较放入同一显式扫描计数器。该计数只针对收到现成图表和顶点序后的发字阶段。
import LoopQFast
namespace LoopLock.Quant.Program
open Family.Net Ternary
open SAT (Raw Three)
set_option maxHeartbeats 900000
variable {I : Type} {G : Family.Net I} {n : Int}

def colScan (a b : Option Int) : Nat → List Signal → Word → Nat → Word × Nat
  | _,[],w,k => (w,k)
  | j,s::l,w,k => colScan a b (j+1) l
      (Ternary.shift j (readAt a s) (readAt b s) ++ w) (k+1)

theorem colScan_eq (a b : Option Int) (j : Nat) (l : List Signal) (w : Word) (k : Nat) :
    colScan a b j l w k=(shiftAll a b j l w,k+l.length) := by
  induction l generalizing j w k with
  | nil => rfl
  | cons s l ih =>
    rw [colScan,shiftAll,ih,List.length_cons,show k+1+l.length=k+l.length.succ by omega]

def rowScan (v : Int) (cap : Nat) : Nat → List Int → List Int × Nat
  | _,[] => ([],0)
  | b,u::us =>
    let t := rowScan v cap (b+cap) us
    if u=v then (bands b cap ++ t.1,t.2+1) else (t.1,t.2+1)

theorem rowScan_eq (v : Int) (cap b : Nat) (vs : List Int) :
    rowScan v cap b vs=(rowsAt v cap b vs,vs.length) := by
  induction vs generalizing b with
  | nil => rfl
  | cons u us ih =>
    rw [rowScan,rowsAt,ih]
    by_cases e : u=v <;> simp [e]

def render (l : List Signal) (base pins : List Int) :
    Option Int → List Int → Word × Nat
  | a,[] => colScan a none 0 l [] 0
  | a,v::vs =>
    let cut := colScan a (some v) 0 l [] 0
    let ls := rowScan v 8 0 base
    let rs := rowScan v 1 (base.length*8) pins
    let t := render l base pins (some v) vs
    (cut.1 ++ (pushRows (ls.1 ++ rs.1) ++ t.1),cut.2+ls.2+rs.2+t.2)

theorem render_eq (l : List Signal) (base pins : List Int) (a : Option Int) (pi : List Int) :
    render l base pins a pi =
    (direct l base pins a pi,(pi.length+1)*l.length+pi.length*(base.length+pins.length)) := by
  induction pi generalizing a with
  | nil => simp [render,direct,colScan_eq]
  | cons v pi ih =>
    simp only [render,direct,ih,colScan_eq,rowScan_eq,List.length_cons,Prod.mk.injEq]
    simp only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul]
    exact ⟨True.intro,by omega⟩

def tally (G : Family.Net I) (x : I → Bool) (pi : List Int) :=
  let t := render (frozenCols G x) G.base G.pins none pi
  (undo t.1,t.2)

theorem reads (G : Family.Net I) (x : I → Bool) {pi : List Int}
    (a : distinct G.vs) (o : Order G.vs pi) :
    tally G x pi=(quick G x pi,(G.vs.length+1)*G.size+G.vs.length*G.vs.length) := by
  have e : G.base.length+G.pins.length=G.vs.length := (List.length_append _ _).symm
  rw [tally,quick,render_eq,o.len a,e,frozen_ok,signedCols_len]

theorem size_le (h : G.Sound) : G.size≤3*G.vs.length := by
  have g := h.graphs (no _)
  have a := total_lt (degree (G.edges (no I))) 4 g.degree_bound
  rw [handshake g,edges,List.length_append,List.length_map] at a
  rw [size,vs,List.length_append,pins,List.length_map]
  rw [vs,List.length_append,pins,List.length_map] at a
  omega

theorem reads_bound (h : G.Sound) (x : I → Bool) {pi : List Int} (o : Order G.vs pi) :
    let n := G.vs.length
    n*n≤(tally G x pi).2 ∧ (tally G x pi).2≤4*(n*n)+3*n := by
  dsimp only
  rw [reads G x h.diff o]
  have a := Nat.mul_le_mul_left (G.vs.length+1) (size_le h)
  rw [Nat.add_mul (G.vs.length) 1 (3*G.vs.length),Nat.one_mul,←Nat.mul_assoc,
      Nat.mul_comm G.vs.length 3,Nat.mul_assoc] at a
  dsimp only
  refine ⟨Nat.le_add_left _ _,?_⟩
  omega

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.tally
#print axioms LoopLock.Quant.Program.reads
#print axioms LoopLock.Quant.Program.reads_bound

