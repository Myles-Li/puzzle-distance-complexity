-- SPDX-License-Identifier: MIT
-- 将抽象相邻交换与真实几何端口逐一对齐。源表从左至右，终表亦从物理左至右。
import RibbonPortMap
import RibbonSchedule
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

open DirectedTRVB Ribbon
variable {A : Type} {xs ys u v : List A} {q : List (Swap A)} {x y : A}

def columns (q : List (Swap A)) := q.map Swap.col
def tag (xs : List A) (q : List (Swap A)) : Port → Option A
  | .frame j => xs.get? j
  | .box h b => (q.get? h).map (fun z => if b then z.active else z.passive)
def event (l r : List A) (x y : A) := l++x::y::r
def headEvent (l : List A) (x y : A) : Swap A := ⟨l.length,x,y⟩

theorem schedule_of (g : Steps xs q ys) : Schedule xs.length (columns q) := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact g.inside _ hz

theorem swap_lookup (l r : List A) (x y : A) (j : Nat) :
    (event l r x y).get? j =
      if j=l.length then some x else if j=l.length+1 then some y
      else (event l r y x).get? j := by
  by_cases e : j=l.length
  · subst j
    rw [event,List.get?_append_right (Nat.le_refl _),Nat.sub_self,List.get?_cons_zero,if_pos rfl]
  by_cases f : j=l.length+1
  · rw [if_neg e,if_pos f,event,List.get?_append_right (by omega),
        show j-l.length=1 by omega]; rfl
  rw [if_neg e,if_neg f,event,event]
  by_cases g : j<l.length
  · rw [List.get?_append g,List.get?_append g]
  rw [List.get?_append_right (by omega),List.get?_append_right (by omega),
    show j-l.length=(j-l.length-2)+1+1 by omega]
  simp only [List.get?_cons_succ]

theorem tag_gate (l r : List A) (x y : A) (q : List (Swap A)) (b : Bool) :
    tag (event l r x y) (headEvent l x y::q) (gate l.length b)=some (if b then x else y) := by
  cases b <;> simp [gate,tag,swap_lookup l r x y,inCol,show l.length+1≠l.length by omega]

theorem tag_lift (l r : List A) (x y : A) (q : List (Swap A)) (s : Port) :
    tag (event l r x y) (headEvent l x y::q) (lift l.length s)=tag (event l r y x) q s := by
  cases s with
  | frame j =>
    by_cases e : j=l.length
    · subst j; simp [lift,tag,headEvent,swap_lookup l r y x]
    by_cases f : j=l.length+1
    · subst j
      simp [lift,tag,headEvent,swap_lookup l r y x,show l.length+1≠l.length by omega]
    simp [lift,tag,swap_lookup l r x y,e,f]
  | box i b => rfl

theorem tag_up (xs : List A) (z : Swap A) (q : List (Swap A)) (s : Port) :
    tag xs (z::q) s.up=tag xs q s := by cases s <;> rfl

theorem tracking (g : Steps xs q ys) (h : s.Valid xs.length q.length) :
    tag xs q s=tag ys q (target (columns q) s) := by
  induction g generalizing s with
  | done l =>
    cases s with
    | frame j => rfl
    | box i b => simp [Port.Valid,Nat.not_lt_zero] at h
  | @swap l x y r q dst _ ih =>
    change tag (event l r x y) (headEvent l x y::q) s=
      tag dst (headEvent l x y::q) (target (l.length::columns q) s)
    rcases split_port l.length s with ⟨b,rfl⟩|⟨u,rfl⟩
    · rw [tag_gate,target_gate]
      cases b <;> rfl
    rw [tag_lift,target_lift,tag_up]
    apply ih
    have v := (lift_valid (m:=(l++x::y::r).length)
      (by simp [List.length_append]; omega) u q.length).mp h
    simpa only [List.length_append,List.length_cons] using v

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.schedule_of
#print axioms RibbonLayout.Bridge.tracking
