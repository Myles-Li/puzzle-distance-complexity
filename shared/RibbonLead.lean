-- SPDX-License-Identifier: MIT
-- 在第 i 层读取余下排程，旧坐标下的行号统一平移 i。
import RibbonSweep
import RibbonTracking
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
namespace Weave
open RibbonLayout.Bridge
variable {C : Type} {top bottom : Ribbon.Port C → Nat} {cs ys : List Nat}
  {m i c j h n : Nat} {u v w : Tip C} {a b : Bool}

def moved (i : Nat) : Port → Port
  | .frame j => .frame j
  | .box h b => .box (i+h) b
@[simp] theorem moved_zero (s : Port) : moved 0 s=s := by cases s <;> simp [moved]
theorem moved_step (i : Nat) (s : Port) : moved i s.up=moved (i+1) s := by
  cases s with
  | frame j => rfl
  | box h b => simp [Port.up,moved,show i+(h+1)=i+1+h by omega]

structure Along (cs : List Nat) (i : Nat) (ys : List Nat) : Prop where
  sum : i+ys.length=cs.length
  bridge : ∀ h b, h<ys.length →
    target cs (.box (i+h) b)=moved i (target ys (.box h b))

theorem Along.start (cs : List Nat) : Along cs 0 cs :=
  ⟨by simp,fun _ _ _ => by simp⟩

theorem Along.step (f : Along cs i (c::ys)) : Along cs (i+1) ys := by
  constructor
  · have e := f.sum
    rw [List.length_cons] at e; omega
  intro h b hh
  have z := f.bridge (h+1) b (Nat.succ_lt_succ hh)
  rw [show i+(h+1)=i+1+h by omega,target,moved_step] at z
  exact z

structure Feeds (top : Ribbon.Port C → Nat) (m : Nat) (cs : List Nat)
    (i : Nat) (ys : List Nat) (j : Nat) (u : Tip C) : Prop where
  valid : (station top u).Valid m cs.length
  goes : target cs (station top u)=moved i (first ys j)
  left : eligible true u

def exitTip (C : Type) (i : Nat) (b : Bool) : Tip C :=
  if b then .pivot i else .cap (.wing i 0)

theorem Along.exit (f : Along cs i (c::ys)) (b : Bool) :
    Feeds top m cs (i+1) ys (outCol c b) (exitTip C i b) := by
  have e : station top (exitTip C i b)=.box i b := by cases b <;> rfl
  constructor
  · rw [e]
    have s := f.sum; rw [List.length_cons] at s
    change i<cs.length; omega
  · rw [e]
    have z := f.bridge 0 b (Nat.succ_pos _)
    rw [Nat.add_zero,target,moved_step] at z
    exact z
  cases b
  · rfl
  exact True.intro

theorem Feeds.step (f : Feeds top m cs i (c::ys) j u) (e : j≠c) (d : j≠c+1) :
    Feeds top m cs (i+1) ys j u := by
  refine ⟨f.valid,?_,f.left⟩
  rw [f.goes,first,if_neg e,if_neg d,moved_step]

theorem Feeds.active (f : Feeds top m cs i (c::ys) c u) :
    Road top bottom m cs u (.pivot i) := by
  refine ⟨f.valid,?_,f.left,True.intro⟩
  rw [f.goes,first,if_pos rfl]
  rfl

theorem Feeds.passive (f : Feeds top m cs i (c::ys) (c+1) u) :
    Road top bottom m cs u (.cap (.wing i 3)) := by
  refine ⟨f.valid,?_,f.left,rfl⟩
  rw [f.goes,first,if_neg (by omega),if_pos rfl]
  rfl

theorem skips (g : Schedule m ys) (e : m≤j) : first ys j=.frame j := by
  induction ys with
  | nil => rfl
  | cons c ys ih =>
    have := g.head
    rw [first,if_neg (by omega),if_neg (by omega),ih g.tail]; rfl

theorem Feeds.finish {z : Ribbon.Port C} (f : Feeds top m cs i ys j u)
    (g : Schedule j ys) (e : bottom z=j) : Road top bottom m cs u (.cap (.frame z)) := by
  refine ⟨f.valid,?_,f.left,True.intro⟩
  rw [f.goes,skips g (Nat.le_refl _)]
  simp [station,moved,e]

def spin : Nat → Nat → List Nat
  | _,0 => []
  | c,n+1 => c::spin (c+1) n

theorem row_spin (x : Ribbon.Port C) (c : Nat) (r : List (Ribbon.Port C)) :
    columns (Ribbon.row x c r)=spin c r.length := by
  induction r generalizing c with
  | nil => rfl
  | cons _ r ih =>
    change c::columns (Ribbon.row x (c+1) r)=c::spin (c+1) r.length
    rw [ih]

theorem Feeds.before (f : Feeds top m cs i (spin c n++ys) j u) (e : j<c) :
    Feeds top m cs (i+n) ys j u := by
  induction n generalizing c i with
  | zero => exact f
  | succ n ih =>
    change Feeds top m cs i (c::(spin (c+1) n++ys)) j u at f
    rw [show i+(n+1)=i+1+n by omega]
    exact ih (c:=c+1) (f.step (by omega) (by omega)) (by omega)

def OneColumn (col : Ribbon.Port C → Nat) := ∀ x y, col x=col y → x=y

theorem station_inj (cl : OneColumn top) (lu : eligible b u) (lv : eligible b v)
    (e : station top u=station top v) : u=v := by
  cases u with
  | pivot i =>
    cases v with
    | pivot j => exact congrArg _ (Port.box.inj e).1
    | cap t => cases t <;> simp [station] at e
  | cap z =>
    cases v with
    | pivot j => cases z <;> simp [station] at e
    | cap t =>
      cases z <;> cases t
      · exact congrArg _ (congrArg _ (cl _ _ (Port.frame.inj e)))
      · contradiction
      · contradiction
      simp only [eligible] at lu lv
      simp only [station,Port.box.injEq] at e
      simp [e.1,lu,lv]

theorem Road.forward (cl : OneColumn bottom) (f : Road top bottom m cs u v)
    (g : Road top bottom m cs u w) : v=w :=
  station_inj cl f.right g.right (f.goes.symm.trans g.goes)
theorem Road.backward (cl : OneColumn top) (q : Schedule m cs)
    (f : Road top bottom m cs u w) (g : Road top bottom m cs v w) : u=v :=
  station_inj cl f.left g.left (target_inj q f.valid g.valid (f.goes.trans g.goes.symm))

end Weave
#print axioms Weave.Road.forward
#print axioms Weave.Road.backward
