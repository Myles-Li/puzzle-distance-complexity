-- SPDX-License-Identifier: MIT
import GeoStageRun
import GeoCircuit
import GeoShell
/-!
第二次访问的各段共用同一外围支集。用对所有置换通用的基准保证外部不泄露选择。
-/
namespace Geo
set_option maxHeartbeats 950000
variable {n q : Nat} {a h X Y Z u w t U W s l V R m d : Int}
    {J K : Perm q → Flow}

def Quiet (a Y U : Int) (f : Flow) :=
  ∀ v, (v.1=a-1 ∨ (v.1=a+5 ∧ (Y≠a+5 ∨ v.2≠U))) → f v=⟨v,0⟩

def Block (n q : Nat) (a h X Y u w t U W s : Int) (J : Perm q → Flow) :=
  ∃ b : Flow, ∀ p : Perm q, ∃ f : Flow, Sound n (X,u) (Y,U) f ∧
    Support (a-1) (a+5) h (a-1) (a+4) (h+1) f ∧ Quiet a Y U f ∧ Compare a q u w t U W s f (J p) b

theorem Block.join (c : Block n q a h X Y u w t U W s J)
    (e : Block n q a h Y Z U W s V R m K) (inner : Y<a+5) :
    Block n q a h X Z u w t V R m (fun p => compose (J p) (K p)) := by
  obtain ⟨b,r⟩ := c
  obtain ⟨b',r'⟩ := e
  refine ⟨compose b b',?_⟩
  intro p
  obtain ⟨f,pf,sf,xf,cf⟩ := r p
  obtain ⟨g,pg,sg,xg,cg⟩ := r' p
  refine ⟨compose f g,pf.join pg,sf.join sg,?_,cf.join cg⟩
  intro v h
  simp only [compose,xf v (by omega),xg v h,Nat.zero_add]

theorem Block.coords (c : Block n q a h X Y u w t U W s J)
    (u' : U=V) (w' : W=R) (s' : s=m) : Block n q a h X Y u w t V R m J := by
  rw [←u',←w',←s']; exact c

theorem Block.next (c : Block n q a h X Y u w t U W s J)
    (e : Block n q a h Y Z U W s V R m (fun _ => unit)) (inner : Y<a+5) :
    Block n q a h X Z u w t V R m J := by
  simpa only [compose_unit] using c.join e inner

theorem Block.first (c : Block n q a h X Y u w t U W s (fun _ => unit))
    (e : Block n q a h Y Z U W s V R m J) (inner : Y<a+5) :
    Block n q a h X Z u w t V R m J := by
  simpa only [unit_compose] using c.join e inner

structure Fit (n q : Nat) (a : Int) : Prop where
  two : 2≤q
  size : 256*q≤n
  top : 3≤a
  bot : a+6≤n

theorem run_block (fit : Fit n q a) (prev : h<u)
    (x : a≤X) (xx : X<a+4) (y : a≤Y) (yy : Y<a+4)
    (adj : X+1=Y ∨ Y+1=X) (lo : 1≤u) (hi : w≤n)
    (j : Nat) (stop : Margin q (u+2*j) (w-2*j) (t+2*j))
    (F : Perm q → Nat → Int → Prop) (ok : ∀ p i, Regular q (F p i)) :
    Block n q a h X X u w t (u+2*j) (w-2*j) (t+2*j)
      (fun p => modelRun X Y (F p) j) := by
  cases fit
  refine ⟨regularRun a X u w j,?_⟩
  intro p
  have b : Bound n q a a X Y u w (F p) :=
    ⟨by omega,by omega,Int.le_refl _,x,xx,y,yy,adj,lo,hi,ok p⟩
  obtain ⟨path,sup,keep⟩ := b.play j stop
  refine ⟨_,path,sup.relax (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega),?_,keep⟩
  intro v h'
  rcases sup v with e|b
  · exact e
  omega

theorem switch_block (fit : Fit n q a) (prev : h<u)
    (x : a≤X) (xx : X<a+4) (y : a≤Y) (yy : Y≤a+5)
    (lo : 1≤u) (stop : Margin q u w t) :
    Block n q a h X Y u w t (u+1) w t (fun _ => unit) := by
  have cmp := compare_jump (Y:=Y) stop xx
  have sup := jump_support (u:=u) (a:=a-1) (b:=a+4)
    (X:=X) (Y:=Y) (by omega) (by omega) (by omega) (by omega)
  cases fit; cases stop
  refine ⟨_,fun _ => ⟨_,sound_jump (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega),
    sup.relax (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),?_,cmp⟩⟩
  intro v off
  rw [jump_act,if_neg (by omega)]
  rcases Int.le_total X Y with h|h
  · rw [drop,line_down h, if_neg (by omega)]
  rw [drop,line_up h, if_neg (by omega)]


theorem marks_regular (p : Perm q) (i : Nat) (lo : 124*(q:Int) ≤ d)
    (hi : d≤144*(q:Int)) : Regular q (marks q p d i) := by
  refine ⟨fun _ _ h k lt => marks_gap p h k lt,?_⟩
  intro z hz
  have := marks_bound p hz
  omega

theorem empty_regular (q : Nat) : Regular q (fun _ => False) := by
  exact ⟨fun _ _ h => h.elim,fun _ h => h.elim⟩
end Geo
