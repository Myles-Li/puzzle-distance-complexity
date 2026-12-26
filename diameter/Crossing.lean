-- SPDX-License-Identifier: MIT
-- 用四行双支路把一次穿越替换成五个异或约束。每个约束后来单独展开为图 7。
-- 这里不借助文字赋值的存在性，无解和可解情形使用同一组结构规则。
import Wall
namespace ArcNet
open Marked
variable {A B : Type}

def mapArc (φ : A → B) (e : Arc A) : Arc B := (φ e.1,e.2)

def Pair.move (p : Pair A) (φ : A → B) (inj : Injective φ) : Pair B where
  a := mapArc φ p.a
  b := mapArc φ p.b
  ne := fun h => p.ne (Prod.ext (inj (congrArg Prod.fst h))
    (congrArg (fun x : Arc B => x.2) h))

def Good (k : Arc A → Bool) (ps : List (Pair A)) :=
  ∀ p, p ∈ ps → Unequal k p

theorem good_cons {k : Arc A → Bool} {p : Pair A} {ps : List (Pair A)} :
    Good k (p::ps) ↔ Unequal k p ∧ Good k ps := by
  constructor
  · intro h
    exact ⟨h p (by simp),fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
  · rintro ⟨hp,hps⟩ q h
    rcases List.mem_cons.mp h with rfl | hq
    · exact hp
    · exact hps q hq

theorem good_map (k : Arc B → Bool) (ps : List (Pair A)) (φ : A → B)
    (inj : Injective φ) :
    Good k (ps.map (fun p => p.move φ inj)) ↔ Good (fun e => k (mapArc φ e)) ps := by
  constructor
  · intro h p hp
    exact h (p.move φ inj) (List.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact h p hp

namespace Wire
open Site
-- 同一弧上有多个端口时，余下的端口既可以排在新件入口前，也可排在出口后。
inductive Trace (p : Pair A) : Arc A → Arc (Site A) → Prop
  | first (e : Arc A) : Trace p e (prior e)
  | afterA : Trace p p.a (top,true)
  | afterB : Trace p p.b (bot,false)

def Route (p r : Pair A) (s : Pair (Site A)) :=
  Trace p r.a s.a ∧ Trace p r.b s.b

def Routed (p : Pair A) (ps : List (Pair A)) (qs : List (Pair (Site A))) : Prop :=
  (∀ r, r ∈ ps → ∃ s, s ∈ qs ∧ Route p r s) ∧
    (∀ s, s ∈ qs → ∃ r, r ∈ ps ∧ Route p r s)

theorem trace_value {p : Pair A} {e : Arc A} {z : Arc (Site A)}
    (tr : Trace p e z) (k : Arc A → Bool) : extend p k z = k e := by
  cases tr <;> rfl

theorem route_value {p r : Pair A} {s : Pair (Site A)}
    (rt : Route p r s) (k : Arc A → Bool) :
    Unequal (extend p k) s ↔ Unequal k r := by
  unfold Unequal
  rw [trace_value rt.1,trace_value rt.2]

theorem routed_good {p : Pair A} {ps : List (Pair A)} {qs : List (Pair (Site A))}
    (rt : Routed p ps qs) (k : Arc A → Bool) : Good (extend p k) qs ↔ Good k ps := by
  constructor
  · intro h r hr
    obtain ⟨s,hs,t⟩ := rt.1 r hr
    exact (route_value t k).mp (h s hs)
  · intro h s hs
    obtain ⟨r,hr,t⟩ := rt.2 s hs
    exact (route_value t k).mpr (h r hr)

theorem old_inj : Injective (@old A) := fun {_ _} => Site.old.inj

def lead (ps : List (Pair A)) := ps.map (fun p => p.move old old_inj)

theorem lead_routed (p : Pair A) (ps : List (Pair A)) : Routed p ps (lead ps) := by
  constructor
  · intro r hr
    exact ⟨r.move old old_inj,List.mem_map.mpr ⟨r,hr,rfl⟩,.first _,.first _⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨r,hr,.first _,.first _⟩

end Wire
namespace Fork
open Wire Wire.Site Row

theorem tag_inj : Injective (@tag A) := by
  intro a b eq
  simpa [drop_tag] using congrArg drop eq

def links (p : Pair (Site A)) : List (Pair (Site (Site A))) :=
  [⟨image p.a,branch r0 true,tag_branch _ _ _⟩,
   ⟨branch r0 false,branch r1 true,by simp [branch,site]⟩,
   ⟨branch r1 false,branch r2 true,by simp [branch,site]⟩,
   ⟨branch r2 false,branch r3 true,by simp [branch,site]⟩,
   ⟨branch r3 false,image p.b,Ne.symm (tag_branch _ _ _)⟩]

def more (p : Pair (Site A)) (ps : List (Pair (Site A))) :=
  links p ++ ps.map (fun r => r.move tag tag_inj)

def joins (k : Arc (Site A) → Bool) (bits : Row → Bool) (p : Pair (Site A)) :=
  k p.a ≠ bits r0 ∧ (!bits r0) ≠ bits r1 ∧ (!bits r1) ≠ bits r2 ∧
    (!bits r2) ≠ bits r3 ∧ (!bits r3) ≠ k p.b

theorem row_eq (i : Bool) : (false == i) = !i := by cases i <;> rfl
theorem row_eq' (i : Bool) : (true == i) = i := by cases i <;> rfl

theorem more_good (p : Pair (Site A)) (ps : List (Pair (Site A)))
    (k : Arc (Site A) → Bool) (bits : Row → Bool) :
    Good (extend k bits) (more p ps) ↔ joins k bits p ∧ Good k ps := by
  simp only [more,links,List.cons_append,List.nil_append,good_cons,good_map,
    Unequal,main_value,aux_value,row_eq,row_eq',joins,and_assoc]
  have eq : (fun e => extend k bits (mapArc tag e)) = k := by
    funext e
    exact main_value k bits e
  rw [eq]

def crossingBits (k : Arc (Site A) → Bool) (p : Pair (Site A)) : Row → Bool :=
  fun _ => !(k p.a)

theorem join_forward {k : Arc (Site A) → Bool} {p : Pair (Site A)}
    (h : Unequal k p) : joins k (crossingBits k p) p := by
  unfold Unequal at h
  unfold joins crossingBits
  cases ha : k p.a <;> cases hb : k p.b <;> simp_all

theorem join_reverse {k : Arc (Site A) → Bool} {p : Pair (Site A)}
    {bits : Row → Bool} (h : joins k bits p) : Unequal k p :=
  (crossing (k p.a) (k p.b)).mp ⟨bits r0,bits r1,bits r2,bits r3,h⟩

theorem cross_forward {g : Network (Site A)} {k : Arc (Site A) → Bool}
    {p : Pair (Site A)} {ps : List (Pair (Site A))}
    (h : Full g k) (ok : Good k (p::ps)) :
    Full (add g) (extend k (crossingBits k p)) ∧
      Good (extend k (crossingBits k p)) (more p ps) := by
  obtain ⟨ne,rest⟩ := good_cons.mp ok
  exact ⟨split_forward h _,(more_good _ _ _ _).mpr ⟨join_forward ne,rest⟩⟩

theorem cross_reverse {g : Network (Site A)} {q : Arc (Site (Site A)) → Bool}
    {p : Pair (Site A)} {ps : List (Pair (Site A))}
    (h : Full (add g) q) (ok : Good q (more p ps)) :
    Full g (read q) ∧ Good (read q) (p::ps) := by
  have he := restored h.out
  have good : Good (extend (read q) (pick q)) (more p ps) := he.symm ▸ ok
  obtain ⟨j,r⟩ := (more_good _ _ _ _).mp good
  exact ⟨split_reverse h,good_cons.mpr ⟨join_reverse j,r⟩⟩

end Fork
end ArcNet

