-- SPDX-License-Identifier: MIT
import FrameOrder

/-! 枚举的前后关系和几何所需的不交区间。上沿端口按变量分组升序，
    下沿按子句及 a,b,c 降序，主圈的匹配端从 Ring.prev 读出。 -/
namespace RibbonLayout.Frame
open DirectedTRVB ArcNet Ribbon Bosboom
variable {X C : Type}

structure Axes (u : FrameSpec X C) where
  lo : X → Nat
  hi : X → Nat
  nonempty : ∀ x, lo x < hi x
  fit : ∀ x, hi x ≤ u.columns
  disjoint : ∀ x y, x≠y → hi x ≤ lo y ∨ hi y ≤ lo x
  smaller : ∀ z, lo (u.owner z) ≤ u.topColumn z ∧ u.topColumn z < hi (u.owner z)
  topOne : ∀ z v, u.topColumn z = u.topColumn v → z=v
  botOne : ∀ z v, u.botColumn z = u.botColumn v → z=v
  botLess : ∀ z, u.botColumn z < u.columns
  first : lo u.root=0
  enter : ∀ x, u.topColumn (u.initial x)=lo x
  follow : ∀ z, match u.later z with
    | none => u.topColumn z+1=hi (u.owner z)
    | some v => u.topColumn z+1=u.topColumn v ∧ u.owner v=u.owner z
  triple : ∀ j, u.botColumn (j,.b)+1=u.botColumn (j,.a) ∧
    u.botColumn (j,.c)+1=u.botColumn (j,.b)
  upper : ∀ x, x≠u.root → ∃ y, u.order.prev (.var x)=.var y ∧ hi y=lo x
  lower : ∀ z : Port C, (∃ x, u.order.prev (.seg z.1 z.2)=.var x ∧
    hi x=u.columns ∧ u.botColumn z + 1=u.columns) ∨
    (∃ v : Port C, u.order.prev (.seg z.1 z.2)=.seg v.1 v.2 ∧
      u.botColumn z + 1=u.botColumn v)

variable [DecidableEq X] [DecidableEq C]
variable (f : Formula X C) (xs : Enum X) (cs : Enum C) (root : X) (j₀ : C)

def group (x : X) := part f x (slots cs).seq
def start (x : X) := offsetOf (group f cs) x xs.seq
def stop (x : X) := start f xs cs x + (group f cs x).length
def column (z : Port C) := pos z (top f xs cs).seq
def lowerColumn (z : Port C) := (slots cs).seq.length-1-pos z (slots cs).seq

def spec : FrameSpec X C where
  root := root
  order := Bosboom.order xs cs j₀
  owner z := f z.1 z.2
  initial x := Ring.first (group f cs x) (j₀,.a)
  later z := nextIn z (group f cs (f z.1 z.2))
  topColumn := column f xs cs
  botColumn := lowerColumn cs
  columns := (slots cs).seq.length

def Used (f : Formula X C) := ∀ x, ∃ z : Port C, f z.1 z.2 = x

theorem listSize : (gather (group f cs) xs.seq).length = (slots cs).seq.length := by
  obtain ⟨_,a,b,_⟩ := (aligns f xs cs).sizes
  exact a.trans b.symm

theorem group_mem (x : X) (z : Port C) : z∈group f cs x ↔ f z.1 z.2=x :=
  (part_iff _ _ _ _).trans (and_iff_right ((slots cs).every _))

theorem occupied (live : Used f) (x : X) : group f cs x≠[] := by
  obtain ⟨z,t⟩ := live x
  have h := (group_mem f cs _ _).mpr t
  intro e
  rw [e] at h
  contradiction

theorem group_column (z : Port C) (x : X) (ok : z∈group f cs x) :
    column f xs cs z=start f xs cs x + pos z (group f cs x) := by
  obtain ⟨l,r,e⟩ := cut (xs.every x)
  obtain ⟨p,q,j⟩ := cut ok
  have a : (top f xs cs).seq=(gather (group f cs) l++p)++z::(q++gather (group f cs) r) := by
    change gather (group f cs) xs.seq=_
    rw [e,gathered,gather,j]
    simp [List.append_assoc]
  rw [column,(pos_split (top f xs cs).clean a).1,start,offset_split _ xs.clean e,
    (pos_split (show Apart (group f cs x) from part_clean f x _ (slots cs).clean) j).1,List.length_append]

theorem col_bounds (z : Port C) :
    start f xs cs (f z.1 z.2) ≤ column f xs cs z ∧
    column f xs cs z < stop f xs cs (f z.1 z.2) := by
  have h := (group_mem f cs _ z).mpr rfl
  rw [group_column _ _ _ _ _ h,stop]
  have := pos_lt h
  omega


theorem col_initial (live : Used f) (x : X) :
    column f xs cs (Ring.first (group f cs x) (j₀,.a))=start f xs cs x := by
  have h := occupied f cs live x
  cases e : group f cs x with
  | nil => contradiction
  | cons v t =>
    have m : v∈group f cs x := by simp [e]
    rw [show Ring.first (v::t) (j₀,.a)=v from rfl,group_column _ _ _ _ x m,e]
    simp [pos]

theorem col_follows (z : Port C) :
    match nextIn z (group f cs (f z.1 z.2)) with
    | none => column f xs cs z+1 = stop f xs cs (f z.1 z.2)
    | some v => column f xs cs z+1=column f xs cs v ∧ f v.1 v.2=f z.1 z.2 := by
  let x := f z.1 z.2
  have h : z∈group f cs x := (group_mem f cs _ _).mpr rfl
  have a : Apart (group f cs x) := part_clean _ _ _ (slots cs).clean
  obtain ⟨l,r,e⟩ := cut h
  obtain ⟨p,n,_⟩ := pos_split a e
  rw [n,group_column _ _ _ _ _ h,p]
  cases r with
  | nil =>
    change _=stop f xs cs x
    rw [stop,e,List.length_append]
    simp
    omega
  | cons v r =>
    have e' : group f cs x=(l++[z])++v::r := by simp [e,List.append_assoc]
    have mem : v∈group f cs x := by simp [e',mem_plus]
    exact ⟨by rw [group_column _ _ _ _ _ mem,(pos_split a e').1,List.length_append]
              simp; omega,
      (group_mem f cs _ _).mp mem⟩

theorem lower_one (z v : Port C) (e : lowerColumn cs z=lowerColumn cs v) : z=v := by
  have a := pos_lt ((slots cs).every z)
  have b := pos_lt ((slots cs).every v)
  unfold lowerColumn at e
  exact pos_inj ((slots cs).every z) ((slots cs).every v) (by omega)

theorem lower_less (z : Port C) : lowerColumn cs z < (slots cs).seq.length := by
  have := pos_lt ((slots cs).every z)
  unfold lowerColumn
  omega

theorem lower_triple (j : C) :
    lowerColumn cs (j,.b)+1=lowerColumn cs (j,.a) ∧
    lowerColumn cs (j,.c)+1=lowerColumn cs (j,.b) := by
  obtain ⟨l,r,e⟩ := cut (cs.every j)
  let p := gather triple l
  let t := gather triple r
  have h : (slots cs).seq=p++(j,.a)::(j,.b)::(j,.c)::t := by
    change gather triple cs.seq=_
    rw [e,gathered,gather]; rfl
  have b : (slots cs).seq=(p++[(j,.a)])++(j,.b)::(j,.c)::t := by
    simp [h,List.append_assoc]
  have c : (slots cs).seq=(p++[(j,.a),(j,.b)])++(j,.c)::t := by
    simp [h,List.append_assoc]
  unfold lowerColumn
  rw [(pos_split (slots cs).clean h).1,(pos_split (slots cs).clean b).1,
    (pos_split (slots cs).clean c).1,h]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega


theorem prev_step {x y : Main X C} {p q : List (Main X C)}
    (e : (spine xs cs).seq=p++x::y::q) : (Bosboom.order xs cs j₀).prev y=x := by
  have h : (Bosboom.order xs cs j₀).next x = y := previous (spine xs cs).clean e _
  rw [←h,(Bosboom.order xs cs j₀).left]

theorem upperPrev (head : xs.seq.head?=some root) (x : X) (ne : x≠root) :
    ∃ y, (Bosboom.order xs cs j₀).prev (.var x)=.var y ∧
      stop f xs cs y=start f xs cs x := by
  obtain ⟨l,r,e⟩ := cut (xs.every x)
  have nl : l≠[] := by
    intro q; subst l; simp [e] at head; exact ne head
  obtain ⟨p,y,s⟩ := lastEntry l nl
  subst l
  have h : xs.seq=p++y::x::r := by simp [e,List.append_assoc]
  have seq : (spine xs cs).seq=p.map headVar ++
      (.var y)::(.var x)::(r.map headVar++(slots cs).seq.map headSeg) := by
    simp [spine,h,List.map_append,List.append_assoc,headVar]
  refine ⟨y,prev_step xs cs j₀ seq,?_⟩
  rw [stop,start,start,offset_split _ xs.clean h,offset_split _ xs.clean e,
    gathered,List.length_append]
  simp [gather]

theorem lowerPrev (head : xs.seq.head?=some root) (z : Port C) :
    (∃ x, (Bosboom.order xs cs j₀).prev (.seg z.1 z.2)=.var x ∧
      stop f xs cs x=(slots cs).seq.length ∧ lowerColumn cs z+1=(slots cs).seq.length) ∨
    (∃ v : Port C, (Bosboom.order xs cs j₀).prev (.seg z.1 z.2)=.seg v.1 v.2 ∧
      lowerColumn cs z+1=lowerColumn cs v) := by
  obtain ⟨p,q,e⟩ := cut ((slots cs).every z)
  by_cases no : p=[]
  · subst p
    have nonempty : xs.seq≠[] := by intro h; rw [h] at head; contradiction
    obtain ⟨l,x,h⟩ := lastEntry xs.seq nonempty
    have seq : (spine xs cs).seq=l.map headVar ++
        (.var x)::(.seg z.1 z.2)::q.map headSeg := by
      simp [spine,h,e,List.map_append,List.append_assoc,headVar,headSeg]
    refine .inl ⟨x,prev_step xs cs j₀ seq,?_,?_⟩
    · rw [stop,start,offset_split _ xs.clean h,←listSize f xs cs,h,gathered,
        List.length_append]
      simp [gather]
    rw [lowerColumn,(pos_split (slots cs).clean e).1,e]
    simp
  obtain ⟨l,v,h⟩ := lastEntry p no
  subst p
  have r : (slots cs).seq=l++v::z::q := by simp [e,List.append_assoc]
  have seq : (spine xs cs).seq=(xs.seq.map headVar ++ l.map headSeg) ++
      (.seg v.1 v.2)::(.seg z.1 z.2)::q.map headSeg := by
    simp [spine,r,List.map_append,List.append_assoc,headSeg]
  refine .inr ⟨v,prev_step xs cs j₀ seq,?_⟩
  rw [lowerColumn,lowerColumn,(pos_split (slots cs).clean e).1,
    (pos_split (slots cs).clean r).1,e]
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

def axes (live : Used f) (head : xs.seq.head?=some root) :
    Axes (spec f xs cs root j₀) where
  lo := start f xs cs
  hi := stop f xs cs
  nonempty x := by
    have t := occupied f cs live x
    rw [stop]
    cases h : group f cs x
    · contradiction
    rw [List.length_cons]; omega
  fit x := Nat.le_trans (frameBoundOffset (group f cs) (xs.every x))
    (Nat.le_of_eq (listSize f xs cs))
  disjoint x y := disjoint _ (xs.every x) (xs.every y)
  smaller := col_bounds f xs cs
  topOne z v := pos_inj ((top f xs cs).every z) ((top f xs cs).every v)
  botOne := lower_one cs
  botLess := lower_less cs
  first := by
    change start f xs cs root=0
    cases h : xs.seq with
    | nil => rw [h] at head; contradiction
    | cons x r =>
      simp [h] at head
      simp [start,h,offsetOf,head]
  enter := col_initial f xs cs j₀ live
  follow := col_follows f xs cs
  triple := lower_triple cs
  upper := upperPrev f xs cs root j₀ head
  lower := lowerPrev f xs cs root j₀ head

#print axioms axes
#print axioms inhabitedPositive

end RibbonLayout.Frame
