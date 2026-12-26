-- SPDX-License-Identifier: MIT
-- 将交点注入有向异名端口对。横弧的转弯层总比竖弧浅。
import MDLayout
namespace MDGrid
open MDScene DirectedTRVB
variable {A T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

theorem trim {x : A} {l : List A} (mem : x∈l) :
    ∃ a b, l=a++x::b := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨[],l,rfl⟩
    obtain ⟨a,b,rfl⟩ := ih m
    exact ⟨y::a,b,rfl⟩

theorem within {l r : List A} (h : Apart l) (sub : ∀ x ∈ l, x ∈ r) :
    l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨a,b,rfl⟩ := trim (sub x (by simp))
    have keep (y) (m : y∈l) : y∈a++b := by
      rcases mem_plus.mp (sub y (List.mem_cons_of_mem _ m)) with hm|hm
      · exact mem_plus.mpr (.inl hm)
      exact mem_plus.mpr (.inr ((List.mem_cons.mp hm).resolve_left (fun e => h.1 (e ▸ m))))
    have p := ih h.2 keep
    simp only [List.length_append,List.length_cons] at p ⊢
    omega

def ordered (x : Crossing N) : Pin T C × Pin T C :=
  if x.val.2.2 then (x.val.1,x.val.2.1) else (x.val.2.1,x.val.1)

theorem order_inj (x y : Crossing N) (e : ordered N x=ordered N y) : x=y := by
  have lx := x.property.1
  have ly := y.property.1
  unfold ordered at e
  split at e <;> split at e
  · rename_i f g
    exact Subtype.eq (Prod.ext (Prod.mk.inj e).1
      (Prod.ext (Prod.mk.inj e).2 (f.trans g.symm)))
  · obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [u,v] at lx; omega
  · obtain ⟨u,v⟩ := Prod.mk.inj e
    rw [u,v] at lx; omega
  rename_i f g
  exact Subtype.eq (Prod.ext (Prod.mk.inj e).2
    (Prod.ext (Prod.mk.inj e).1 (by simp_all)))

theorem cross_count :
    (crossings N).seq.length+(pins N).seq.length ≤ (pins N).seq.length*(pins N).seq.length := by
  have both := apart_join
    (apartImg (crossings N).clean (order_inj N))
    (apartImg (f:=fun i => (i,i)) (pins N).clean (fun _ _ e => (Prod.mk.inj e).1))
  have ne (p) (a : p ∈ (crossings N).seq.map (ordered N))
      (b : p ∈ (pins N).seq.map (fun i => (i,i))) : False := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨i,_,e⟩ := List.mem_map.mp b
    have h := x.property.1
    unfold ordered at e
    split at e <;> obtain ⟨u,v⟩ := Prod.mk.inj e
    · rw [← u, ← v] at h; omega
    rw [← u, ← v] at h; omega
  have bound := within (both ne) (fun i _ => (pair (pins N) (pins N)).every i)
  rw [List.length_append,List.length_map,List.length_map,pair_length] at bound
  exact bound

end MDGrid
#print axioms MDGrid.cross_count
