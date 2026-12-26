-- SPDX-License-Identifier: MIT
import MDVStream
import MDRoadProof
/-!
每张牌只离目标一步时，当前位置决定下一张能减距的牌。
故直达段的严格访问也只有一种实现。最后统一成分段翻译器。
-/
namespace MDJoin
open MDVisit MDScene
namespace Tape
set_option maxHeartbeats 1000000
variable {s t u : Stock} {a b c d y z : Cell} {v w cs : Word} {parts : List Word}

def Short (s : Stock) := ∀ x z, (x,z)∈s → md x z≤1

theorem forced (near : Short s) (act : Step false s a b) : (b,a)∈s := by
  obtain ⟨_,_,z,m,h⟩ := act
  have fall := h.resolve_left (by decide)
  have dist := near _ _ m
  have eq : a=z := (zero _ _).mp (by omega)
  rw [eq]; exact m

theorem distinct (fresh : Fresh (s.map Prod.snd)) (p : (a,c)∈s) (q : (b,c)∈s) :
    a=b := by
  induction s with
  | nil => contradiction
  | cons h s ih =>
    obtain ⟨off,rest⟩ := fresh
    rcases List.mem_cons.mp p with i|r <;> rcases List.mem_cons.mp q with j|t
    · exact congrArg Prod.fst (i.trans j.symm)
    · subst h; exact False.elim (off (List.mem_map.mpr ⟨_,t,rfl⟩))
    · subst h; exact False.elim (off (List.mem_map.mpr ⟨_,r,rfl⟩))
    exact ih rest r t

theorem targets (s : Stock) (a b : Cell) : (move s a b).map Prod.snd=s.map Prod.snd := by
  rw [move,List.map_map]
  apply congrArg (fun f => s.map f)
  funext x
  simp only [Function.comp_def]
  split <;> rfl

theorem settled_frozen (s0 : Settled s) (act : Step false s a b) : False := by
  obtain ⟨_,_,z,m,h⟩ := act
  have fall := h.resolve_left (by decide)
  rw [(zero _ _).mpr (s0 _ _ m)] at fall
  omega

theorem Short.after (near : Short s) (act : Step false s a b)
    (fresh : Fresh (s.map Prod.fst)) : Short (move s a b) := by
  intro y z m
  obtain ⟨⟨x,w⟩,mem,e⟩ := List.mem_map.mp m
  change (if x=b then (a,w) else (x,w))=(y,z) at e
  split at e
  · rename_i eq
    subst x
    have u := uniq_token fresh mem (forced near act)
    subst w; cases e; simp [md]
  cases e
  exact near _ _ mem

theorem Short.deterministic (near : Short s) (f : Fresh (s.map Prod.fst))
    (g : Fresh (s.map Prod.snd)) (x : Trail a v c) (y : Trail a w d)
    (p : Play false s v t) (q : Play false s w u) (last : Settled t) (done : Settled u) :
    v=w := by
  induction x generalizing s w with
  | nil =>
    cases p
    cases y with
    | nil => rfl
    | cons =>
      cases q with
      | cons step _ => exact False.elim (settled_frozen last step)
  | @cons a b _c v _tail ih =>
    cases p with
    | cons act more =>
      cases y with
      | nil =>
        cases q
        exact False.elim (settled_frozen done act)
      | @cons _ b' _ w' tail' =>
        cases q with
        | cons act' more' =>
          have eq := distinct g (forced near act) (forced near act')
          subst b'
          apply congrArg (List.cons (a,b))
          exact ih (near.after act f) (fresh_after (vacant_off act.2.1) f)
            (by rwa [targets]) tail' more more'

theorem road_unique {mid : List Cell} (link : chain adj a mid b)
    (fresh : Fresh (a::mid++[b])) (vis : Visits (road a mid b) cs parts)
    (ok : Valid (road a mid b) (join parts)) : parts=[roadWalk a mid b] := by
  have calls := (road_legal link fresh cs).mp ⟨_,vis,ok⟩
  subst cs
  cases vis with
  | @cons _ _ v _ _ _ visit tail =>
    cases tail
    rw [join,join,List.append_nil] at ok
    have good := road_well link fresh
    have near : Short (roadTiles a mid b) := fun x z m => Nat.le_of_eq (road_near link m)
    obtain ⟨_,t,p,done⟩ := ok
    obtain ⟨u,q,last⟩ := road_play link fresh
    have start : Begin (road a mid b) none a := List.mem_cons_self _ _
    have out : b∈(road a mid b).outs := List.mem_cons_self _ _
    obtain ⟨tr,_⟩ := road_shape (mid:=mid) start (fun x h => h) out (good.outCore _ out)
    have eq := near.deterministic good.sourceFresh good.targetFresh
      (travel visit) (travel tr) p q done last
    rw [eq]


#print axioms Short.deterministic
#print axioms road_unique
end Tape
end MDJoin
