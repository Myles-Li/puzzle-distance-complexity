-- SPDX-License-Identifier: MIT
import MDTrailWord
import MDVPrice

/-!
左上根口。唯一改变位置的根牌由 (1,0) 去 (0,1)，必须经原空格。
(1,1) 的保护牌始终归位。非根牌的曼哈顿矩形都避开这两格。
-/
namespace MDJoin
open MDVisit
set_option maxHeartbeats 1300000

def shell (s : Stock) : Stock := ((1,0),(0,1))::((1,1),(1,1))::s
def center (s : Stock) : Stock := ((0,0),(0,1))::((1,1),(1,1))::s
def finish (s : Stock) : Stock := ((0,1),(0,1))::((1,1),(1,1))::s

def surround (u : Word) : Word := ((0,0),(1,0))::(u++[((0,1),(0,0))])

def Shield (s : Stock) :=
  ∀ x z, (x,z)∈s → ∀ y, md x y+md y z=md x z → y≠(0,0) ∧ y≠(1,1)

def Avoid (u : Word) :=
  ∀ x y, (x,y)∈u → (x≠(0,0) ∧ x≠(1,1)) ∧ (y≠(0,0) ∧ y≠(1,1))

theorem shell_amount (s : Stock) : amount (shell s)=amount s+2 := by
  rw [shell,amount,amount,show md (1,0) (0,1)=2 by decide,
    show md (1,1) (1,1)=0 by decide]
  omega

theorem surround_length (u : Word) : (surround u).length=u.length+2 := by
  simp [surround]

variable {s t v : Stock} {x y z a b c : Cell} {u w : Word} {loose : Bool}

theorem move_mem (m : (a,b)∈s) :
    (if a=y then x else a,b) ∈ move s x y := by
  apply List.mem_map.mpr
  exact ⟨(a,b),m,by simp only; split <;> rfl⟩

theorem agrees (steps : Play loose s w t) (last : Settled t) :
    ∀ a b c, (a,b)∈s → (a,c)∈s → b=c := by
  induction steps with
  | nil => exact fun a b c l r => (last a b l).symm.trans (last a c r)
  | cons _ _ ih =>
    intro a b c l r
    exact ih last _ _ _ (move_mem l) (move_mem r)

theorem md_self (x : Cell) : md x x=0 := by simp [md]
theorem md_tri (x y z : Cell) : md x z≤md x y+md y z := by unfold md; omega

theorem Shield.left (off : Shield s) (m : (x,z)∈s) : x≠(0,0) ∧ x≠(1,1) :=
  off x z m x (by rw [md_self,Nat.zero_add])

theorem Shield.next (off : Shield s) (act : Step false s x y)
    (uniq : ∀ b c,(y,b)∈s → (y,c)∈s → b=c) : Shield (move s x y) := by
  obtain ⟨near,_,z,hit,h⟩ := act
  have fall := h.resolve_left (by decide)
  intro a b m p mid
  obtain ⟨⟨c,d⟩,old,eq⟩ := List.mem_map.mp m
  change (if c=y then (x,d) else (c,d))=(a,b) at eq
  split at eq
  · rename_i e
    subst c
    have same := uniq d z old hit
    subst d
    cases eq
    apply off y z hit p
    have i := md_tri y x p
    have j := md_tri y p z
    have flip : md y x=1 := by unfold md at near ⊢; omega
    omega
  cases eq
  exact off _ _ old _ mid


theorem first_move (start : (1,0)∉s.map Prod.fst) :
    move (shell s) (0,0) (1,0)=center s := by
  have e := fixed_off (x:=(0,0)) start
  change ((0,0),(0,1))::((1,1),(1,1))::move s (0,0) (1,0)=center s
  rw [e]; rfl

theorem last_move (clear : (0,0)∉s.map Prod.fst) :
    move (center s) (0,1) (0,0)=finish s := by
  have e := fixed_off (x:=(0,1)) clear
  change ((0,1),(0,1))::((1,1),(1,1))::move s (0,1) (0,0)=finish s
  rw [e]; rfl

theorem middle_move (left : y≠(0,0)) (right : y≠(1,1)) :
    move (center s) x y=center (move s x y) := by
  simp [move,center,Ne.symm left,Ne.symm right]

theorem forced_entrance (off : Shield s) (act : Step false (shell s) (0,0) y) :
    y=(1,0) := by
  obtain ⟨near,_,z,hit,h⟩ := act
  have fall := h.resolve_left (by decide)
  rcases List.mem_cons.mp hit with eq|rest
  · cases eq; rfl
  rcases List.mem_cons.mp rest with eq|m
  · cases eq; contradiction
  have flipped : md y (0,0)=1 := by unfold md at near ⊢; omega
  exact False.elim ((off _ _ m (0,0) (by omega)).1 rfl)

theorem blocked_exit (off : Shield s) (act : Step false (finish s) (0,0) y) :
    False := by
  obtain ⟨near,_,z,hit,h⟩ := act
  have fall := h.resolve_left (by decide)
  rcases List.mem_cons.mp hit with eq|rest
  · cases eq; contradiction
  rcases List.mem_cons.mp rest with eq|m
  · cases eq; contradiction
  have flipped : md y (0,0)=1 := by unfold md at near ⊢; omega
  exact (off _ _ m (0,0) (by omega)).1 rfl

theorem Shield.clear (off : Shield s) : (0,0)∉s.map Prod.fst := by
  intro m
  obtain ⟨⟨a,b⟩,h,e⟩ := List.mem_map.mp m
  exact (off.left h).1 e


theorem inner_end (off : Shield s) (act : Step false (center s) x (0,0)) :
    x=(0,1) := by
  obtain ⟨_,_,z,hit,h⟩ := act
  have fall := h.resolve_left (by decide)
  rcases List.mem_cons.mp hit with eq|rest
  · cases eq
    apply Prod.ext <;> unfold md at fall <;> omega
  rcases List.mem_cons.mp rest with eq|m
  · cases eq
  exact False.elim ((off.left m).1 rfl)

theorem inner_exact (off : Shield s) (path : Trail x w (0,0))
    (steps : Play false (center s) w t) (last : Settled t) :
    ∃ u v, Trail x u (0,1) ∧ Play false s u v ∧ Settled v ∧ w=u++[((0,1),(0,0))] := by
  induction w generalizing x s with
  | nil =>
    cases steps
    have bad : ((0,0):Cell)=(0,1) := last _ _ (List.Mem.head _)
    contradiction
  | cons p w ih =>
    obtain ⟨a,b⟩ := p
    cases path with
    | cons tail =>
      cases steps with
      | cons act next =>
        by_cases close : b=(0,0)
        · subst b
          have eq := inner_end off act
          subst x
          rw [last_move off.clear] at next
          cases tail with
          | nil =>
            cases next
            exact ⟨[],s,.nil,.nil,(fun i j m =>
              last i j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))),rfl⟩
          | cons =>
            cases next with
            | cons h => exact False.elim (blocked_exit off h)
        have clear : b≠(1,1) := by
          intro e
          subst b
          obtain ⟨_,_,z,hit,h⟩ := act
          have fall := h.resolve_left (by decide)
          rcases List.mem_cons.mp hit with e|rest
          · cases e
          rcases List.mem_cons.mp rest with e|m
          · cases e; rw [md_self] at fall; omega
          exact (off.left m).2 rfl
        have localStep : Step false s x b := by
          obtain ⟨near,free,z,hit,h⟩ := act
          refine ⟨near,fun i m => free i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)),
            z,?_,h⟩
          rcases List.mem_cons.mp hit with e|rest
          · cases e; contradiction
          rcases List.mem_cons.mp rest with e|m
          · cases e; contradiction
          exact m
        have same := agrees (Play.cons act next) last
        have off' := off.next localStep (fun u v i j => same b u v
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ i))
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j)))
        rw [middle_move close clear] at next
        obtain ⟨u,v,run,localPlay,solved,eq⟩ := ih off' tail next
        exact ⟨_,v,.cons run,.cons localStep localPlay,solved,congrArg (List.cons (x,b)) eq⟩

theorem inner (off : Shield s) (path : Trail x w (0,0))
    (steps : Play false (center s) w t) (last : Settled t) :
    ∃ u v, Trail x u (0,1) ∧ Play false s u v ∧ Settled v := by
  obtain ⟨u,v,run,play,done,_⟩ := inner_exact off path steps last
  exact ⟨u,v,run,play,done⟩

theorem shell_exact (off : Shield s) (start : (1,0)∉s.map Prod.fst)
    (path : Trail (0,0) w (0,0)) (steps : Play false (shell s) w t) (last : Settled t) :
    ∃ u v, Trail (1,0) u (0,1) ∧ Play false s u v ∧ Settled v ∧ w=surround u := by
  cases path with
  | nil =>
    cases steps
    have bad : ((1,0):Cell)=(0,1) := last _ _ (List.Mem.head _)
    contradiction
  | cons tail =>
    cases steps with
    | cons act next =>
      have eq := forced_entrance off act
      cases eq
      rw [first_move start] at next
      obtain ⟨u,v,run,play,done,eq⟩ := inner_exact off tail next last
      exact ⟨u,v,run,play,done,congrArg (List.cons ((0,0),(1,0))) eq⟩

theorem shell_elim (off : Shield s) (start : (1,0)∉s.map Prod.fst)
    (sol : ∃ w t, Trail (0,0) w (0,0) ∧ Play false (shell s) w t ∧ Settled t) :
    ∃ u v, Trail (1,0) u (0,1) ∧ Play false s u v ∧ Settled v := by
  obtain ⟨w,t,path,steps,last⟩ := sol
  obtain ⟨u,v,run,play,done,_⟩ := shell_exact off start path steps last
  exact ⟨u,v,run,play,done⟩

#print axioms shell_elim



theorem play_append (a : Play loose s u t) (b : Play loose t w v) : Play loose s (u++w) v := by
  induction a with
  | nil => exact b
  | cons step _ ih => exact .cons step (ih b)

theorem open_center (empty : (0,0)∉s.map Prod.fst)
    (steps : Play true s u v) (avoid : Avoid u) :
    Play true (center s) u (center v) ∧
    (0,0)∉v.map Prod.fst ∧ v.map Prod.snd=s.map Prod.snd := by
  induction steps with
  | nil => exact ⟨.nil,empty,rfl⟩
  | @cons s t x y w act _ ih =>
    obtain ⟨⟨x₀,x₁⟩,y₀,y₁⟩ := avoid x y (List.Mem.head _)
    have next : (0,0)∉(move s x y).map Prod.fst :=
      fun h => (move_uses h).elim (Ne.symm x₀) empty
    obtain ⟨play,clear,targets⟩ := ih next
      (fun a b h => avoid a b (List.mem_cons_of_mem _ h))
    have goal : (move s x y).map Prod.snd=s.map Prod.snd := by
      rw [move,List.map_map]
      apply congrArg (fun f => s.map f)
      funext a
      simp only [Function.comp_def]
      split <;> rfl
    refine ⟨.cons ?_ ?_,clear,targets.trans goal⟩
    · obtain ⟨near,free,z,hit,down⟩ := act
      refine ⟨near,?_,z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit),down⟩
      intro p h
      rcases List.mem_cons.mp h with e|r
      · exact x₀ (congrArg Prod.fst e)
      rcases List.mem_cons.mp r with e|m
      · exact x₁ (congrArg Prod.fst e)
      exact free p m
    rw [middle_move y₀ y₁]; exact play

theorem shell_intro (clear : (0,0)∉s.map Prod.fst) (start : (1,0)∉s.map Prod.fst)
    (last : (0,1)∉s.map Prod.snd) (path : Trail (1,0) u (0,1)) (steps : Play true s u v)
    (close : Settled v) (avoid : Avoid u) :
    Trail (0,0) (surround u) (0,0) ∧ Play true (shell s) (surround u) (finish v) ∧
    Settled (finish v) ∧ (surround u).length=u.length+2 := by
  obtain ⟨run,free,same⟩ := open_center clear steps avoid
  refine ⟨.cons (path.cat (.cons .nil)),.cons ?_ ?_,?_,surround_length _⟩
  · refine ⟨by decide,?_,(0,1),List.Mem.head _,Or.inl rfl⟩
    intro z h
    rcases List.mem_cons.mp h with e|r
    · cases e
    rcases List.mem_cons.mp r with e|m
    · cases e
    exact clear (List.mem_map.mpr ⟨_,m,rfl⟩)
  · rw [first_move start]
    apply play_append run
    refine .cons ⟨by decide,?_,(0,1),List.Mem.head _,Or.inl rfl⟩ ?_
    · intro z h
      rcases List.mem_cons.mp h with e|r
      · cases e
      rcases List.mem_cons.mp r with e|m
      · cases e
      rw [←same] at last
      exact last (List.mem_map.mpr ⟨_,m,(close _ _ m).symm⟩)
    rw [last_move free]
    exact .nil
  intro a b h
  rcases List.mem_cons.mp h with e|r
  · cases e; rfl
  rcases List.mem_cons.mp r with e|m
  · cases e; rfl
  exact close a b m

#print axioms shell_intro


end MDJoin
