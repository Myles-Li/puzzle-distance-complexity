-- SPDX-License-Identifier: MIT
-- 直达段的几何、预算和调用语义。独立于真实盘的补全。
import MDRoad
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
namespace MDJoin
open MDVisit MDScene
variable {a b c x y z : Cell} {mid : List Cell} {s t : Stock} {w : Word}

theorem road_sources (a : Cell) (mid : List Cell) (b : Cell) :
    (roadTiles a mid b).map Prod.fst=mid++[b] := by
  induction mid generalizing a with
  | nil => rfl
  | cons x mid ih => simp [roadTiles,ih]

theorem road_targets (a : Cell) (mid : List Cell) (b : Cell) :
    (roadTiles a mid b).map Prod.snd=a::mid := by
  induction mid generalizing a with
  | nil => rfl
  | cons x mid ih => simp [roadTiles,ih]

theorem road_mem {ys : List Cell} : x∈ys++[b] ↔ x∈ys ∨ x=b := by
  induction ys with
  | nil => simp
  | cons _ ys ih => simp [ih,or_assoc]

theorem road_fresh {ys : List Cell} (h : Fresh (ys++[b])) : Fresh ys ∧ b∉ys := by
  induction ys with
  | nil => simp [Fresh]
  | cons x ys ih =>
    rw [List.cons_append,Fresh,road_mem,not_or] at h
    obtain ⟨f,off⟩ := ih h.2
    exact ⟨⟨h.1.1,f⟩,by simp [off,Ne.symm h.1.2]⟩

theorem road_adj {a b : Cell} (near : adj a b) : md b a=1 ∧ md a b=1 := by
  unfold adj at near; unfold md; omega

theorem road_near (link : chain adj a mid b) (hit : (x,z)∈roadTiles a mid b) :
    md x z=1 := by
  induction mid generalizing a with
  | nil =>
    have eq : (x,z)=(b,a) := by simpa [roadTiles] using hit
    cases eq
    exact (road_adj link).1
  | cons y mid ih =>
    rw [chain] at link
    rcases List.mem_cons.mp hit with m|tail
    · cases m; exact (road_adj link.1).1
    exact ih link.2 tail

theorem road_amount (link : chain adj a mid b) :
    amount (road a mid b).tiles=mid.length+1 := by
  change amount (roadTiles a mid b)=_
  induction mid generalizing a with
  | nil => simp [roadTiles,amount,(road_adj link).1]
  | cons x mid ih =>
    rw [chain] at link
    rw [roadTiles,amount,(road_adj link.1).1,ih link.2,List.length_cons]
    omega

theorem road_well (link : chain adj a mid b) (fresh : Fresh (a::mid++[b])) :
    Well (road a mid b) := by
  have tgt : Fresh (a::mid) ∧ b∉a::mid := road_fresh (ys:=a::mid) fresh
  change a∉mid++[b] ∧ Fresh (mid++[b]) at fresh
  obtain ⟨fm,out⟩ := road_fresh fresh.2
  have fx : a∉mid ∧ a≠b := not_or.mp (fun e => fresh.1 (road_mem.mpr e))
  constructor
  · intro x; simp [road,road_sources]
  · intro z; simp [road,road_targets,road_mem,or_comm]
  · simp only [road,road_sources]; exact fresh.2
  · simp only [road,road_targets]; exact tgt.1
  · exact fm
  · simp [road,Fresh]
  · simp [road,Fresh]
  · intro x z h; have := road_near link h; omega
  · intro x z h y eq xo zo
    have one := road_near link h
    apply False.elim
    have nz {i j : Cell} (ne : i≠j) : 0<md i j := by
      by_cases hz : md i j=0
      · unfold md at hz; exact False.elim (ne (by apply Prod.ext <;> omega))
      omega
    have p := nz (Ne.symm xo)
    have q := nz zo
    omega
  · simp [road,fx.2]
  · simp [road,fx.1]
  · simp [road,out]
end MDJoin
#print axioms MDJoin.road_well
#print axioms MDJoin.road_amount

namespace MDJoin
open MDVisit MDScene
variable {a b c x y z : Cell} {mid : List Cell} {s t : Stock} {w : Word}

def roadWalk (a : Cell) : List Cell → Cell → Word
  | [], b => [(a,b)]
  | x::xs, b => (a,x)::roadWalk x xs b

theorem road_avoids {u : Cell} (off : u∉a::mid++[b])
    (m : (x,y)∈roadWalk a mid b) : x≠u ∧ y≠u := by
  induction mid generalizing a with
  | nil =>
    simp [roadWalk] at m
    simp at off
    exact ⟨fun e => off.1 (e.symm.trans m.1),fun e => off.2 (e.symm.trans m.2)⟩
  | cons h mid ih =>
    change u∉a::h::(mid++[b]) at off
    rw [List.mem_cons,not_or] at off
    rcases List.mem_cons.mp m with e|tail
    · cases e; exact ⟨Ne.symm off.1,fun e => off.2 (List.mem_cons.mpr (.inl e.symm))⟩
    exact ih off.2 tail

theorem road_park (p : Play false s w t) (off : ∀ x y, (x,y)∈w → x≠a ∧ y≠a) :
    Play false ((a,a)::s) w ((a,a)::t) := by
  induction p with
  | nil => exact .nil
  | @cons s t x y w act _ ih =>
    obtain ⟨na,nb⟩ := off _ _ (List.mem_cons_self _ _)
    obtain ⟨near,free,z,m,h⟩ := act
    have vac : Vacant ((a,a)::s) x := by
      intro u hit
      rcases List.mem_cons.mp hit with e|mem
      · exact na (congrArg Prod.fst e)
      exact free u mem
    refine .cons ⟨near,vac,z,List.mem_cons_of_mem _ m,h⟩ ?_
    have eq : move ((a,a)::s) x y=(a,a)::move s x y := by simp [move,Ne.symm nb]
    rw [eq]
    exact ih (fun i j h => off i j (List.mem_cons_of_mem _ h))

theorem road_unchanged (a b : Cell) (h : b∉s.map Prod.fst) : move s a b=s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    obtain ⟨x,z⟩ := e
    simp only [List.map_cons,List.mem_cons,not_or] at h
    have q := ih h.2
    simp [move] at q
    simp [move,Ne.symm h.1,q]

theorem road_play (link : chain adj a mid b) (fresh : Fresh (a::mid++[b])) :
    ∃ t, Play false (roadTiles a mid b) (roadWalk a mid b) t ∧ Settled t := by
  change a∉mid++[b] ∧ Fresh (mid++[b]) at fresh
  have vac : Vacant (roadTiles a mid b) a := by
    intro z m
    apply fresh.1
    rw [← road_sources a]
    exact List.mem_map.mpr ⟨_,m,rfl⟩
  induction mid generalizing a with
  | nil =>
    have one := road_adj link
    refine ⟨[(a,a)],.cons ⟨one.2,vac,a,List.mem_cons_self _ _,.inr ?_⟩ ?_,?_⟩
    · rw [one.1]; simp [md]
    · simp [move,roadTiles]; exact .nil
    · intro u v h
      have e : (u,v)=(a,a) := by simpa using h
      cases e; rfl
  | cons x mid ih =>
    rw [chain] at link
    have step := road_adj link.1
    have inner : x∉mid++[b] ∧ Fresh (mid++[b]) := fresh.2
    have notIn : x∉(roadTiles x mid b).map Prod.fst := by rw [road_sources]; exact inner.1
    have vac' : Vacant (roadTiles x mid b) x :=
      fun _ m => notIn (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨t,p,done⟩ := ih link.2 inner vac'
    refine ⟨(a,a)::t,.cons ⟨step.2,vac,a,List.mem_cons_self _ _,.inr ?_⟩ ?_,?_⟩
    · rw [step.1]; simp [md]
    · have eq : move ((x,a)::roadTiles x mid b) a x=(a,a)::roadTiles x mid b := by
        have h := road_unchanged a x notIn
        simp [move] at h
        simp [move,h]
      rw [roadTiles,eq]
      exact road_park p (fun _ _ h => road_avoids fresh.1 h)
    · intro i j m
      rcases List.mem_cons.mp m with h|h
      · cases h; rfl
      exact done _ _ h

end MDJoin

namespace MDJoin
open MDVisit MDScene
variable {a b c d x y z : Cell} {mid : List Cell} {s t : Stock} {w u : Word} {p : Piece}

theorem road_shape {q : Option Cell} (start : Begin p q a)
    (interior : ∀ x, x∈mid → x∈p.core) (endp : b∈p.outs) (exit : b∉p.core) :
    Visit p a (roadWalk a mid b) b ∧ Shape p q (roadWalk a mid b) := by
  induction mid generalizing a q with
  | nil =>
    refine ⟨.stop endp exit,.cons start (.inr endp) ?_⟩
    rw [after,if_neg exit]
    exact .nil
  | cons x mid ih =>
    have mem := interior _ (List.mem_cons_self _ _)
    have begin : Begin p (after p x) x := by simp [Begin,after,mem]
    obtain ⟨v,sh⟩ := ih begin (fun y h => interior _ (List.mem_cons_of_mem _ h))
    exact ⟨.next mem v,.cons start (.inl mem) sh⟩

-- 当入口既不是核心格也不是出口格时，第一次进入留下的牌
-- 在本次访问的其余步中不可能再被移走。
theorem road_occupied (act : Step false s a b)
    (prior : c=a ∨ ∃ z, (c,z)∈s) (off : c≠b) : ∃ z, (c,z)∈move s a b := by
  rcases prior with eq|⟨z,m⟩
  · obtain ⟨z,m,_⟩ := act.2.2
    exact ⟨z,List.mem_map.mpr ⟨(b,z),m,by simp [eq]⟩⟩
  exact ⟨z,List.mem_map.mpr ⟨(c,z),m,by simp [off]⟩⟩

theorem road_keep (v : Visit p a w b) (run : Play false s (w++u) t)
    (before : c=a ∨ ∃ z, (c,z)∈s) (off : c∉p.core) (no : c∉p.outs) :
    ∃ r, Play false r u t ∧ ∃ z, (c,z)∈r := by
  induction v generalizing s with
  | stop mem _ =>
    cases run with
    | cons act tail =>
      exact ⟨_,tail,road_occupied act before (fun eq => no (eq.symm ▸ mem))⟩
  | next mem _ ih =>
    cases run with
    | cons act tail =>
      exact ih tail (.inr (road_occupied act before (fun eq => off (eq.symm ▸ mem))))

theorem road_free (v : Visit p a w b) (run : Play false s (w++u) t) : Vacant s a := by
  cases v <;> cases run with
  | cons act _ => exact act.2.1

theorem road_paid (link : chain adj a mid b) : ¬Settled (roadTiles a mid b) := by
  intro done
  cases mid with
  | nil =>
    have e : b=a := done b a (List.mem_cons_self _ _)
    have one := (road_adj link).1
    simp [e,md] at one
  | cons x mid =>
    have e : x=a := done x a (List.mem_cons_self _ _)
    have one := (road_adj link.1).1
    simp [e,md] at one
end MDJoin

namespace MDJoin
open MDVisit MDScene
variable {a b c d : Cell} {mid : List Cell} {s t : Stock} {w u : Word}

theorem road_end (v : Visit (road a mid b) c w d) : d=b := by
  induction v with
  | stop mem _ => simpa [road] using mem
  | next _ _ ih => exact ih

theorem road_legal (link : chain adj a mid b) (fresh : Fresh (a::mid++[b]))
    (calls : Word) : Legal (road a mid b) calls ↔ calls=[(a,b)] := by
  have ok := road_well link fresh
  have inlet : a∈(road a mid b).ins := List.mem_cons_self _ _
  have outlet : b∈(road a mid b).outs := List.mem_cons_self _ _
  constructor
  · rintro ⟨parts,vis,_,t,run,done⟩
    cases vis with
    | nil =>
      cases run
      exact False.elim (road_paid link done)
    | @cons x y w cs ws entry v rest =>
      have ex : x=a := by simpa [road] using entry
      have ey := road_end v
      subst x; subst y
      cases rest with
      | nil => rfl
      | @cons x y w' cs' ws' entry' v' _ =>
        have ex : x=a := by simpa [road] using entry'
        subst x
        rw [join,join] at run
        obtain ⟨r,tail,z,hit⟩ := road_keep v run (.inl rfl) (ok.inCore _ inlet) (ok.inOut _ inlet)
        exact False.elim (road_free v' tail z hit)
  rintro rfl
  have start : Begin (road a mid b) none a := inlet
  obtain ⟨vis,sh⟩ := road_shape (mid:=mid) start (fun _ h => h) outlet (ok.outCore _ outlet)
  obtain ⟨t,p,done⟩ := road_play link fresh
  refine ⟨[roadWalk a mid b],.cons inlet vis .nil,?_⟩
  rw [join,join,List.append_nil]
  exact ⟨sh,t,p,done⟩

end MDJoin
#print axioms MDJoin.road_legal
