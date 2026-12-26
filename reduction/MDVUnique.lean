-- SPDX-License-Identifier: MIT
import MDVResult
/-!
严格调用词唯一决定局部步字。用实际动作核验各个分段。
此处不把付费词的唯一性作为输入，也不在付费情形作此断言。
-/
namespace MDVisit
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
variable {p : Piece} {w cs : Word} {parts : List Word} {x y : Cell}
  {s t : Stock} {q : Option Cell} {rev : Word}

def chunks (p : Piece) : Word → List Word
  | [] => []
  | (a,b)::w =>
    let r := chunks p w
    if b ∈ p.core then
      match r with
      | [] => [[(a,b)]]
      | u::us => ((a,b)::u)::us
    else [(a,b)]::r

theorem Visit.chunks_append (v : Visit p x w y) (tail : Word) :
    chunks p (w++tail)=w::chunks p tail := by
  induction v with
  | stop _ e => simp [chunks,e]
  | next m _ ih => rw [List.cons_append,chunks,if_pos m,ih]

theorem Visits.chunks_join (v : Visits p cs parts) : chunks p (join parts)=parts := by
  induction v with
  | nil => rfl
  | cons _ run _ ih => rw [join,run.chunks_append,ih]

def lookup (p : Piece) (cs : Word) : List (List Word) → List Word
  | [] => []
  | u::us => if visitCheck p cs u then u else lookup p cs us

def program (p : Piece) : List (List Word) :=
  if p=tap then earlyProgram false ++ lateProgram
  else if p=backup then earlyProgram true
  else if p=clock then clockProgram
  else crossProgram

def emit (p : Piece) (cs : Word) : List Word := lookup p cs (program p)

def verify (p : Piece) : Nat → Stock → Option Cell → Word → Bool
  | 0,s,q,rev =>
    if q=none ∧ settledB s=true then
      let w := rev.reverse
      decide (chunks p w=emit p (read p none w))
    else true
  | n+1,s,q,rev =>
    (entries p q).all fun x =>
      s.all fun t =>
        if md x t.1=1 ∧ md x t.2+1=md t.1 t.2 ∧ stepCheck false s x t.1=true then
          verify p n (move s x t.1) (after p t.1) ((x,t.1)::rev)
        else true

def precise (p : Piece) := verify p (amount p.tiles) p.tiles none []

theorem verify_ok (run : Play false s w t) (endOk : Settled t)
    (form : Shape p q w) (test : verify p w.length s q rev=true) :
    chunks p (rev.reverse++w) = emit p (read p none (rev.reverse++w)) := by
  induction run generalizing q rev with
  | nil =>
    cases form
    simp only [List.length_nil,verify,(settled_iff _).mpr endOk,if_true,
      and_self,decide_eq_true_eq] at test
    rw [List.append_nil]
    exact test
  | @cons s t x y w act _ ih =>
    cases form with
    | cons start _ tail =>
      obtain ⟨near,off,z,m,h⟩ := act
      have fall := h.resolve_left (by decide)
      have act' : stepCheck false s x y=true := by
        simp only [stepCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
        refine ⟨⟨near,?_⟩,⟨y,z⟩,m,rfl,Or.inr fall⟩
        rintro ⟨a,b⟩ hit eq
        change a=x at eq
        subst a
        exact off b hit
      rw [List.length_cons,verify] at test
      have cand := List.all_eq_true.mp (List.all_eq_true.mp test x (entries_mem start)) (y,z) m
      rw [if_pos (show md x y=1 ∧ md x z+1=md y z ∧ stepCheck false s x y=true
         from ⟨near,fall,act'⟩)] at cand
      have found := ih endOk tail cand
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using found

theorem emitted (good : Well p) (test : precise p=true) (v : Visits p cs parts)
    (ok : Valid p (join parts)) : parts=emit p cs := by
  have len := good.valid_length ok
  obtain ⟨shape,t,run,last⟩ := ok
  unfold precise at test
  rw [←len] at test
  have h : chunks p (join parts) = emit p (read p none (join parts)) :=
    verify_ok run last shape test
  rwa [v.chunks_join,v.read_join] at h

theorem precise_tap : precise tap=true := by decide
theorem precise_backup : precise backup=true := by decide
theorem precise_clock : precise clock=true := by decide
theorem precise_cross : precise cross=true := by decide


/-- 四类门均支持确定的严格调用翻译。 -/
def Kind (p : Piece) := p=tap ∨ p=backup ∨ p=clock ∨ p=cross

theorem Kind.test (k : Kind p) : Well p ∧ precise p=true := by
  rcases k with rfl|rfl|rfl|rfl
  · exact ⟨tap_well,precise_tap⟩
  · exact ⟨backup_well,precise_backup⟩
  · exact ⟨clock_well,precise_clock⟩
  · exact ⟨cross_well,precise_cross⟩

def serve (m : Mount) (p : Piece) (cs : Word) : List Word :=
  (emit p (m.inv.map cs)).map m.map

theorem serve_unique (m : Mount) (k : Kind p) (vis : Visits (m.install p) cs parts)
    (ok : Valid (m.install p) (join parts)) : parts=serve m p cs := by
  have run := m.inv.visits vis
  rw [m.reverse_piece] at run
  have check := m.inv.physical ok
  rw [m.reverse_piece,←m.inv.join_eq] at check
  have rem := emitted k.test.1 k.test.2 run check
  unfold serve
  rw [←rem,List.map_map]
  have eq : m.map ∘ m.inv.map=id := by
    funext a
    simp [Mount.map,List.map_map,Function.comp_def,Mount.pair,m.placed]
  simp [eq]

theorem serve_ok (m : Mount) (k : Kind p) (ok : Legal (m.install p) cs) :
    Visits (m.install p) cs (serve m p cs) ∧ Valid (m.install p) (join (serve m p cs)) := by
  obtain ⟨parts,v,h⟩ := ok
  rw [←serve_unique m k v h]
  exact ⟨v,h⟩

#print axioms serve_unique
#print axioms serve_ok

end MDVisit
