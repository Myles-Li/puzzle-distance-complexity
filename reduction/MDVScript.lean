-- SPDX-License-Identifier: MIT
import MDVRoute
import MDCallInstalled
import MDFSubdivision
/-!
任意有限网络的求解字。函数 send 和 parse 都直接计算。
严格解与所有可行且保底位为零的网络模式之间逐项互逆。
-/
namespace MDCalls.Script
open MDVisit MDJoin MDGrid Parking Belt.Reversed
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2000
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
   {ρ σ : T → Bool} {xs ys : List (MDFlow.Port T C)} {ws : Word}

def send (ρ : T → Bool) (xs : List (MDFlow.Port T C)) : Word :=
  RouteBook.print (layout N) N.guard (fixtures N) ρ (MDFlow.widen (split N) ρ xs)

def parse (ws : Word) : T → Bool :=
  RouteBook.parse (figure (units N) (ready N) (installed N)) N.guard (fixtures N) ws

def Solves (ws : Word) :=
  MDJoin.Follows (layout N).n (board (layout N).n (printing N)) ws (rowGoal (layout N).n)

def ExactWord (ws : Word) := Solves N ws ∧ ws.length=amount (printing N)

def requests := 2*(3*N.taps.seq.length+2*N.clocks.seq.length+2*(crossings N).seq.length)+1

def ticks (ρ : T → Bool) (xs : List (MDFlow.Port T C)) :=
  RouteBook.ticks (layout N) N.guard (fixtures N) (ρ N.guard)
    (RouteBook.series (layout N) ρ (MDFlow.widen (split N) ρ xs))

theorem send_ok (v : MDFlow.Valid N ρ xs) :
    Solves N (send N ρ xs) ∧
    (send N ρ xs).length=amount (printing N)+(if ρ N.guard then 2 else 0) ∧
    parse N (send N ρ xs)=ρ ∧ ticks N ρ xs ≤ Tape.cost (requests N) (send N ρ xs).length := by
  obtain ⟨p,l,r,b⟩ := RouteBook.run (units N) (ready N) (installed N)
    (installed_root N) (v.widen (split N))
  rw [MDFlow.wide_length (N:=N) (v.widen (split N)) (crossings N)] at b
  exact ⟨p,l,r,b⟩

theorem parse_send (v : MDFlow.Valid N ρ xs) : parse N (send N ρ xs)=ρ :=
  (send_ok N v).2.2.1

theorem send_exact (v : MDFlow.Valid N ρ xs) (off : ρ N.guard=false) :
    ExactWord N (send N ρ xs) := by
  have k := send_ok N v
  exact ⟨k.1,by rw [k.2.1,off];rfl⟩

theorem send_parse (ok : ExactWord N ws) :
    ∃ ys, MDFlow.Valid N (parse N ws) ys ∧ parse N ws N.guard=false ∧
      send N (parse N ws) ys=ws := by
  obtain ⟨zs,v,off,rebuild⟩ := RouteBook.reverse (units N) (ready N) (installed N)
    (installed_root N) ok.1 ok.2
  refine ⟨MDFlow.erase zs,MDFlow.WideValid.erase (N:=N) v,off,?_⟩
  rw [send,parse,MDFlow.WideValid.rebuild (N:=N) v]
  exact rebuild

theorem send_inj (v : MDFlow.Valid N ρ xs) (u : MDFlow.Valid N σ ys)
    (same : send N ρ xs=send N σ ys) : ρ=σ ∧ xs=ys := by
  have eq := (parse_send N v).symm.trans ((congrArg (parse N) same).trans (parse_send N u))
  subst σ
  exact ⟨rfl,v.route.unique u.route⟩

theorem parse_inj {vs : Word} (a : ExactWord N ws) (b : ExactWord N vs)
    (same : parse N ws=parse N vs) : ws=vs := by
  obtain ⟨xs,v,_,l⟩ := send_parse N a
  obtain ⟨ys,u,_,r⟩ := send_parse N b
  rw [same] at v l
  rw [v.route.unique u.route] at l
  exact l.symm.trans r

#print axioms send
#print axioms parse
#print axioms send_ok
#print axioms parse_send
#print axioms send_parse
#print axioms parse_inj

end MDCalls.Script
