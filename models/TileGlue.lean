-- SPDX-License-Identifier: MIT
-- 闭包沿局部线、相对端口及新增桥边传播，覆盖普通管与两类端头。
import TileLines
namespace Tiles.Map
open TileCharge Coarse Upper.Forge
variable {a : Map} {m : Int} {r : Grid.Kit} {j i k : Nat} {b p q : Cell}
  {u : Port} {e : Segment} {F : Segment → Prop}

def Lit (a : Map) (r : Grid.Kit) (j : Nat) (F : Segment → Prop) (b : Cell) (i : Nat) :=
  a.label b i=j → ∀ p q, a.Touch b i p q → Chosen r j F (origin b p) (origin b q)

theorem Laid.local_fill (l : a.Laid m r) (con : Connected r j F) (t : a.Touch b i p q)
    (lit : Chosen r j F (origin b p) (origin b q)) : a.Lit r j F b i := by
  intro name
  apply l.verified.through b i (fun x y => Chosen r j F (origin b x) (origin b y))
  · refine ⟨fun _ _ _ h => h.swap,?_⟩
    intro x y z free _ uz h
    exact h.pass con (l.free_local uz free) (l.step_local uz) (l.inner uz name)
  exact ⟨p,q,t,lit⟩

theorem Laid.to_bridge (l : a.Laid m r) (con : Connected r j F)
    (t : a.lead b u=some i) (name : a.label b i=j) (lit : a.Lit r j F b i) :
    Chosen r j F (origin b u.foot) (origin (u.neighbor b) u.flip.foot) := by
  obtain ⟨p,touch⟩ := (l.verified.term _ _ _ t).1
  exact (lit name _ _ touch).pass con (l.free_contact _ _) (bridge_adj _ _) (l.bridge t name)

theorem Laid.from_bridge (l : a.Laid m r) (con : Connected r j F)
    (t : a.lead b u=some i)
    (lit : Chosen r j F (origin b u.foot) p) : a.Lit r j F b i := by
  intro name
  obtain ⟨q,touch⟩ := (l.verified.term _ _ _ t).1
  have c := lit.pass con (l.free_contact _ _) (l.step_local touch) (l.inner touch name)
  exact l.local_fill con touch c name

theorem Laid.propagate (l : a.Laid m r) (con : Connected r j F) :
    a.Closed j (a.Lit r j F) := by
  intro b i u k name t opposite lit
  exact l.from_bridge con opposite (l.to_bridge con t name lit).swap

theorem Laid.any_light (l : a.Laid m r) (con : Connected r j F)
    (u : e.Used r j) (h : F e) : ∃ b i, a.Used b i ∧ a.label b i=j ∧ a.Lit r j F b i := by
  have lit := Chosen.of_used u h
  obtain ⟨b,i,p,t,x,name⟩ := l.plain u
  rw [x] at lit
  refine ⟨b,i,?_,name,?_⟩
  · obtain ⟨q,touch⟩ := l.verified.touch_of_arm t
    exact ⟨p,q,touch⟩
  rcases t with ⟨q,touch,y⟩|⟨port,lead,rfl,_⟩
  · rw [y] at lit
    exact l.local_fill con touch lit
  exact l.from_bridge con lead lit

theorem Laid.finish (l : a.Laid m r) (con : Connected r j F)
    (all : ∀ b i, a.Used b i → a.label b i=j → a.Lit r j F b i)
    (use : e.Used r j) : F e := by
  obtain ⟨b,i,p,t,x,name⟩ := l.plain use
  obtain ⟨z,touch⟩ := l.verified.touch_of_arm t
  have lit := all b i ⟨p,z,touch⟩ name
  apply Chosen.read (j:=j) (r:=r)
  rw [x]
  rcases t with ⟨q,inner,y⟩|⟨port,lead,rfl,y⟩
  · rw [y]; exact lit name _ _ inner
  rw [y]
  exact l.to_bridge con lead name lit

theorem Laid.light_seed (l : a.Laid m r) (con : Connected r j F) {t : Bool}
    (g : a.Ray p t i) (first : F (Segment.mk p t)) : a.Lit r j F source i := by
  intro name
  have c := Chosen.of_used (l.ray g name) first
  apply l.local_fill con g _ name
  rw [zero_move,zero_move]
  exact c

theorem Laid.plain_exists (l : a.Laid m r) (fib : a.Fibers r.P r.Q r.rest)
    (mem : j∈r.rest) : ∃ e : Segment, e.Used r j := by
  obtain ⟨b,i,t,name⟩ := fib.plain _ mem
  exact l.witness t name

theorem Laid.fibers (l : a.Laid m r) (fib : a.Fibers r.P r.Q r.rest)
    (mem : j∈r.rest) (con : Connected r j F)
    (seed : ∃ e : Segment, e.Used r j ∧ F e) (use : e.Used r j) : F e := by
  obtain ⟨f,used,h⟩ := seed
  exact l.finish con (fib.connected j mem _ (l.propagate con) (l.any_light con used h)) use

theorem Laid.center (l : a.Laid m r) (fib : a.Fibers r.P r.Q r.rest)
    (con : Connected r r.P F) (first : ∀ i, F (Segment.turn i)) (use : e.Used r r.P) : F e :=
  l.finish con (fib.center _ (l.propagate con) (fun t _ hit => l.light_seed con hit (first t))) use

theorem Laid.tails (l : a.Laid m r) (fib : a.Fibers r.P r.Q r.rest)
    {t : Bool} (con : Connected r (r.Q t) F) (first : F (Segment.start t))
    (use : e.Used r (r.Q t)) : F e :=
  l.finish con (fib.tails t _ (l.propagate con) (fun _ hit => l.light_seed con hit first)) use

#print axioms Laid.fibers
#print axioms Laid.center
#print axioms Laid.tails
end Tiles.Map

