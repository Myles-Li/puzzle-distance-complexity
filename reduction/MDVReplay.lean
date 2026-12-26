-- SPDX-License-Identifier: MIT
import MDVPrice
/-!
充足性使用明确的逐步计划。先按入口出口表分段检查，再在同一牌表上核验
所有动作，故各访问之间不会重置牌位。保底只验实际走法与总费用。
-/
namespace MDVisit
set_option maxHeartbeats 800000

variable {p : Piece} {x y z : Cell} {w cs : Word} {parts : List Word}
    {s : Stock} {q : Option Cell} {loose : Bool}

theorem Visit.shape (v : Visit p x w y) (start : Begin p q x)
    {tail} (rest : Shape p none tail) : Shape p q (w++tail) := by
  induction v generalizing q with
  | stop out off =>
    refine .cons start (Or.inr out) ?_
    rw [after,if_neg off]; exact rest
  | next inside _ ih =>
    refine .cons start (Or.inl inside) ?_
    rw [after,if_pos inside]
    exact ih rfl

theorem Visits.shape (v : Visits p cs parts) : Shape p none (join parts) := by
  induction v with
  | nil => exact .nil
  | cons start run _ ih => exact run.shape (q:=none) start ih

def localCheck (p : Piece) (last : Cell) : Cell → Word → Bool
  | _,[] => false
  | x,(a,b)::tail =>
    if b∈p.core then decide (a=x) && localCheck p last b tail
    else decide (a=x ∧ b=last ∧ b∈p.outs ∧ tail=[])

theorem local_ok (h : localCheck p y x w=true) : Visit p x w y := by
  induction w generalizing x with
  | nil => contradiction
  | cons t w ih =>
    obtain ⟨a,b⟩ := t
    rw [localCheck] at h
    split at h
    · rename_i inside
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨rfl,next⟩ := h
      exact .next inside (ih next)
    rename_i off
    obtain ⟨rfl,rfl,out,rfl⟩ := of_decide_eq_true h
    exact .stop out off

def visitCheck (p : Piece) : Word → List Word → Bool
  | [],[] => true
  | (x,y)::cs,w::parts => decide (x∈p.ins) && localCheck p y x w && visitCheck p cs parts
  | _,_ => false

theorem visit_ok (h : visitCheck p cs parts=true) : Visits p cs parts := by
  induction cs generalizing parts with
  | nil => cases parts with
    | nil => exact .nil
    | cons => contradiction
  | cons t cs ih =>
    obtain ⟨x,y⟩ := t
    cases parts with
    | nil => contradiction
    | cons w ws =>
      simp only [visitCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      exact .cons h.1.1 (local_ok h.1.2) (ih h.2)

def stepCheck (loose : Bool) (s : Stock) (x y : Cell) :=
  decide (md x y=1) && s.all (fun t => decide (t.1≠x)) &&
  s.any (fun t => decide (t.1=y ∧ (loose=true ∨ md x t.2+1=md y t.2)))

theorem step_ok (h : stepCheck loose s x y=true) : Step loose s x y := by
  simp only [stepCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨⟨near,empty⟩,⟨a,z⟩,mem,eq,fall⟩ := h
  change a=y at eq
  subst a
  exact ⟨near,fun b hit => empty (x,b) hit rfl,z,mem,fall⟩

def playCheck (loose : Bool) : Stock → Word → Bool
  | s,[] => s.all (fun t => decide (t.1=t.2))
  | s,(x,y)::w => stepCheck loose s x y && playCheck loose (move s x y) w

theorem play_ok (h : playCheck loose s w=true) : ∃ t, Play loose s w t ∧ Settled t := by
  induction w generalizing s with
  | nil =>
    simp only [playCheck,List.all_eq_true,decide_eq_true_eq] at h
    exact ⟨_,.nil,fun x y m => h (x,y) m⟩
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    rw [playCheck,Bool.and_eq_true] at h
    obtain ⟨t,tail,endOk⟩ := ih h.2
    exact ⟨t,.cons (step_ok h.1) tail,endOk⟩


def covered (p : Piece) (loose : Bool) (calls : List Word) (programs : List (List Word)) :=
  calls.all fun cs => programs.any fun parts =>
    visitCheck p cs parts && playCheck loose p.tiles (join parts) &&
      decide (loose=true → (join parts).length=amount p.tiles+2)

theorem covered_ok {calls : List Word} {programs : List (List Word)}
    (h : covered p loose calls programs=true) (mem : cs∈calls) :
    ∃ parts, Visits p cs parts ∧ Physical p loose (join parts) ∧
      (loose=true → (join parts).length=amount p.tiles+2) := by
  obtain ⟨parts,_,found⟩ := List.any_eq_true.mp (List.all_eq_true.mp h cs mem)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at found
  have plan := visit_ok found.1.1
  exact ⟨_,plan,⟨plan.shape,play_ok found.1.2⟩,found.2⟩

theorem covered_legal {calls : List Word} {programs : List (List Word)}
    (h : covered p false calls programs=true) (mem : cs∈calls) : Legal p cs := by
  obtain ⟨parts,vis,valid,_⟩ := covered_ok h mem
  exact ⟨_,vis,valid⟩

theorem covered_paid {calls : List Word} {programs : List (List Word)}
    (h : covered p true calls programs=true) (mem : cs∈calls) : Extra p cs := by
  obtain ⟨parts,vis,paid,len⟩ := covered_ok h mem
  exact ⟨_,vis,paid,len rfl⟩

def trail (x : Cell) : List Cell → Word
  | [] => []
  | y::ys => (x,y)::trail y ys

def orders (a b c : Word) := [[a,b,c],[a,c,b],[c,a,b]]

#print axioms covered_legal
#print axioms covered_paid


end MDVisit
