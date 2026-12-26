-- 不交并。用偶、奇整数分别标记两分量，任意整数顶点号均适用。
import LoopDistance
namespace LoopLock.SumGraph
open LoopLock

def tag (c : Bool) (i : Int) : Int := 2*i+(if c then 1 else 0)
def color (i : Int) : Bool := decide (i%2=1)
def raw (i : Int) : Int := i/2

theorem tag_color (c : Bool) (i : Int) : color (tag c i)=c := by
  unfold color tag
  cases c <;> simp <;> omega

theorem tag_raw (c : Bool) (i : Int) : raw (tag c i)=i := by
  unfold raw tag
  cases c <;> simp <;> omega

theorem color_tag (i : Int) : tag (color i) (raw i)=i := by
  unfold tag color raw
  simp only [decide_eq_true_eq]
  split <;> omega

theorem tag_inj {c d : Bool} {i j : Int} (e : tag c i = tag d j) : c=d ∧ i=j := by
  have a := congrArg color e
  have b := congrArg raw e
  rw [tag_color,tag_color] at a
  rw [tag_raw,tag_raw] at b
  exact ⟨a,b⟩

theorem tag_eq {c d : Bool} {i j : Int} : tag c i=tag d j ↔ c=d ∧ i=j :=
  ⟨tag_inj,fun h => by rw [h.1,h.2]⟩

def mark (c : Bool) (s : Slot) : Slot := (tag c s.1,tag c s.2)
def unionV (vs ws : List Int) := vs.map (tag false) ++ ws.map (tag true)
def unionE (es fs : List Slot) := es.map (mark false) ++ fs.map (mark true)

theorem tag_member {c d : Bool} {xs : List Int} {x : Int} :
    tag c x ∈ xs.map (tag d) ↔ c=d ∧ x ∈ xs := by
  constructor
  · intro h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    obtain ⟨a,b⟩ := tag_inj e
    exact ⟨a.symm,b ▸ m⟩
  · rintro ⟨e,h⟩; subst d; exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem member_left {vs ws : List Int} {x : Int} :
    tag false x ∈ unionV vs ws ↔ x ∈ vs := by rw [unionV,mem_cat,tag_member,tag_member]; simp

theorem member_right {vs ws : List Int} {x : Int} :
    tag true x ∈ unionV vs ws ↔ x ∈ ws := by rw [unionV,mem_cat,tag_member,tag_member]; simp

theorem union_length (vs ws : List Int) :
    (unionV vs ws).length = vs.length+ws.length := by simp [unionV]

theorem union_distinct {vs ws : List Int} (v : distinct vs) (w : distinct ws) :
    distinct (unionV vs ws) := by
  refine distinct_cat.mpr ⟨distinct_map v (fun _ _ _ _ e => (tag_inj e).2),
    distinct_map w (fun _ _ _ _ e => (tag_inj e).2),?_⟩
  intro i a b
  obtain ⟨x,_,e⟩ := List.mem_map.mp a
  subst i
  cases (tag_member.mp b).1

theorem union_order {vs ws xs ys : List Int} (a : Order vs xs) (b : Order ws ys) :
    Order (unionV vs ws) (unionV xs ys) := by
  refine ⟨union_distinct a.diff b.diff,?_⟩
  intro i
  rw [unionV,unionV,mem_cat,mem_cat,map_equiv a.members,map_equiv b.members]


theorem tagged_edge {c d e : Bool} {x y : Int} {es : List Slot} :
    (tag c x,tag d y) ∈ es.map (mark e) ↔ c=e ∧ d=e ∧ (x,y) ∈ es := by
  constructor
  · intro h
    obtain ⟨⟨u,v⟩,m,t⟩ := List.mem_map.mp h
    have a := tag_inj (Prod.mk.inj t).1
    have b := tag_inj (Prod.mk.inj t).2
    exact ⟨a.1.symm,b.1.symm,by rw [←a.2,←b.2]; exact m⟩
  · rintro ⟨h,k,m⟩
    subst c; subst d
    exact List.mem_map.mpr ⟨_,m,rfl⟩

theorem left_adj (es fs : List Slot) (x y : Int) :
    adjacent (unionE es fs) (tag false x) (tag false y) ↔ adjacent es x y := by
  simp only [unionE,adjacent,mem_cat,tagged_edge]; simp

theorem right_adj (es fs : List Slot) (x y : Int) :
    adjacent (unionE es fs) (tag true x) (tag true y) ↔ adjacent fs x y := by
  simp only [unionE,adjacent,mem_cat,tagged_edge]; simp

theorem cross_adj (es fs : List Slot) (x y : Int) :
    ¬adjacent (unionE es fs) (tag false x) (tag true y) := by
  simp only [unionE,adjacent,mem_cat,tagged_edge]; simp

theorem simple_r {fs : List Slot} (f : noRepeat fs) : noRepeat (fs.map (mark true)) := by
  induction fs with
  | nil => exact True.intro
  | cons s fs ih =>
    rw [List.map_cons,noRepeat]
    have a := right_adj [] fs s.1 s.2
    exact ⟨fun h => f.1 (a.mp h),ih f.2⟩

theorem simple_union {es fs : List Slot} (e : noRepeat es) (f : noRepeat fs) :
    noRepeat (unionE es fs) := by
  induction es with
  | nil => exact simple_r f
  | cons s es ih =>
    exact ⟨fun h => e.1 ((left_adj es fs _ _).mp h),ih e.2⟩

#print axioms simple_union


theorem degree_map (es : List Slot) (c d : Bool) (x : Int) :
    degree (es.map (mark c)) (tag d x)=if d=c then degree es x else 0 := by
  unfold degree
  induction es with
  | nil => simp [isum]
  | cons s es ih =>
    rw [List.map_cons,isum,ih,isum]
    by_cases h : d=c <;> simp [mark,bit,tag_eq,h]

theorem degree_union (es fs : List Slot) (c : Bool) (x : Int) :
    degree (unionE es fs) (tag c x)=if c then degree fs x else degree es x := by
  have t : degree (unionE es fs) (tag c x) =
      degree (es.map (mark false)) (tag c x)+degree (fs.map (mark true)) (tag c x) :=
    isum_cat _ _ _
  rw [t,degree_map,degree_map]
  cases c <;> simp

theorem union_graph {vs ws : List Int} {es fs : List Slot} {cap : Nat}
    (a : Graph vs es cap) (b : Graph ws fs cap) :
    Graph (unionV vs ws) (unionE es fs) cap := by
  refine ⟨a.cap_ge,union_distinct a.points b.points,?_,simple_union a.simple b.simple,?_⟩
  · intro p m
    rcases mem_cat.mp m with q|q
    · obtain ⟨s,h,e⟩ := List.mem_map.mp q
      subst p
      obtain ⟨x,y,n⟩ := a.endpoints s h
      exact ⟨member_left.mpr x,member_left.mpr y,fun t => n (tag_inj t).2⟩
    · obtain ⟨s,h,e⟩ := List.mem_map.mp q
      subst p
      obtain ⟨x,y,n⟩ := b.endpoints s h
      exact ⟨member_right.mpr x,member_right.mpr y,fun t => n (tag_inj t).2⟩
  · intro p m
    rcases mem_cat.mp m with q|q
    · obtain ⟨x,h,e⟩ := List.mem_map.mp q
      subst p
      rw [degree_union]; exact a.degree_bound _ h
    · obtain ⟨x,h,e⟩ := List.mem_map.mp q
      subst p
      rw [degree_union]; exact b.degree_bound _ h

#print axioms union_graph
end LoopLock.SumGraph
