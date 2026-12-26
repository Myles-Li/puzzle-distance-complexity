-- SPDX-License-Identifier: MIT
-- 去掉根后，轨迹的精确字长由端口数决定。
import MDFCompile
namespace MDFlow
open DirectedTRVB Port MDScene
variable {A T C X : Type}

theorem pop_mem {x : A} {xs : List A} (m : x∈xs) :
    ∃ l r : List A, xs=l++x::r := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨[],ys,rfl⟩
    obtain ⟨l,r,w⟩ := ih h
    exact ⟨y::l,r,by rw [w];rfl⟩

theorem distinct_le {xs ys : List A} (d : Apart xs) (f : ∀ x, x∈xs → x∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨l,r,w⟩ := pop_mem (f x (List.mem_cons_self _ _))
    subst ys
    have s : ∀ y, y∈xs → y∈l++r := by
      intro y h
      have k := f y (List.mem_cons_of_mem x h)
      rw [mem_plus,List.mem_cons] at k
      rcases k with a|e|b
      · exact mem_plus.mpr (Or.inl a)
      · subst y; exact False.elim (d.1 h)
      · exact mem_plus.mpr (Or.inr b)
    have b := ih d.2 s
    rw [List.length_append] at b
    rw [List.length_cons,List.length_append,List.length_cons]
    omega

theorem enum_length {xs : List A} (d : Apart xs) (m : ∀ i,i∈xs) (e : Enum A) :
    xs.length=e.seq.length :=
  Nat.le_antisymm (distinct_le d (fun i _ => e.every i))
    (distinct_le e.clean (fun i _ => m i))

def gatePins (t : T) : List (Port T C) := [tap t false,tap t true,back t]
def gateOwner : Port T C → Option T
  | .tap t _ | .back t => some t
  | .clock _ _ => none

def portEnum (a : Enum T) (b : Enum C) : Enum (Port T C) where
  seq := gather gatePins a.seq ++ (double b).seq.map (fun x : C × Bool => clock x.1 x.2)
  every := by
    intro i
    apply mem_plus.mpr
    cases i with
    | clock c z => exact Or.inr (List.mem_map.mpr ⟨(c,z),(double b).every _,rfl⟩)
    | back t => exact Or.inl (mem_gather.mpr ⟨t,a.every t,by simp [gatePins]⟩)
    | tap t z => exact Or.inl (mem_gather.mpr ⟨t,a.every t,by cases z <;> simp [gatePins]⟩)
  clean := by
    refine apart_join (apart_gather a.clean gateOwner ?_ ?_)
      (apart_image (double b).clean ?_) ?_
    · intro t; simp [gatePins,Apart]
    · intro t i m
      simp only [gatePins,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl <;> rfl
    · rintro ⟨c,z⟩ ⟨d,b⟩ e
      cases e; rfl
    · intro i m n
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp n
      obtain ⟨t,_,h⟩ := mem_gather.mp m
      simp [gatePins] at h

theorem port_size (a : Enum T) (b : Enum C) :
    (portEnum a b).seq.length=3*a.seq.length+2*b.seq.length := by
  change (gather (gatePins (C:=C)) a.seq ++ (double b).seq.map (fun x : C × Bool => clock x.1 x.2)).length=_
  rw [List.length_append,List.length_map,double_size,len_gather (f:=gatePins (C:=C) (T:=T)) (n:=3) _ (fun _ => rfl)]

theorem valid_length {N : Net T C} {ρ : T → Bool} {xs : List (Port T C)}
    (h : Valid N ρ xs) : xs.length=3*N.taps.seq.length+2*N.clocks.seq.length :=
  (enum_length h.clean h.every (portEnum N.taps N.clocks)).trans (port_size _ _)

theorem fresh_apart {xs : List A} (d : Fresh xs) : Apart xs := by
  induction xs with
  | nil => trivial
  | cons _ _ ih => exact ⟨d.1,ih d.2⟩

theorem wide_length {N : Net T C} {s : Split N.wire X} {ρ : T → Bool}
    {xs : List (Mark T C X)} (h : WideValid s ρ xs) (e : Enum X) :
    xs.length=3*N.taps.seq.length+2*N.clocks.seq.length+2*e.seq.length := by
  rw [enum_length (fresh_apart h.clean) h.every (union (portEnum N.taps N.clocks) (double e)),
      union_size,port_size,double_size]

#print axioms valid_length
#print axioms wide_length
end MDFlow
