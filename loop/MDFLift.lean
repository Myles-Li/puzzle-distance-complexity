-- SPDX-License-Identifier: MIT
-- 每个左点接 δ 个叶，每个组接 (n+1)δ 个同邻域的右点。
import MDFGroups
namespace MDFlow.Bip.Source
open DirectedTRVB
variable {I J : Type} (F : Triple I J)

abbrev Pad (A : Type) := Sum (Token I) (A × Fin (n F+1))
abbrev Hub := Pad F (Group I J)
abbrev Ray := Pad F (Slot I J)
abbrev Right := Hub F × Fin (δ F)
abbrev Edge := Ray F × Fin (δ F)

def hubs : Enum (Hub F) := union (tokens F) (pairs (groups F) (finite _))
def rays : Enum (Ray F) := union (tokens F) (pairs (slots F) (finite _))

def first : Ray F → Token I
  | .inl v => v
  | .inr (p,_) => value F p

def second : Ray F → Hub F
  | .inl v => .inl v
  | .inr (p,i) => .inr (name p,i)

def graph : Graph (Token I) (Right F) (Edge F) where
  left := tokens F
  right := pairs (hubs F) (finite _)
  edges := pairs (rays F) (finite _)
  fst e := first F e.1
  snd e := (second F e.1,e.2)

theorem sizes :
    (graph F).left.seq.length=2*n F ∧
    (graph F).right.seq.length=δ F*(2*n F+(n F+1)*(n F+m F)) ∧
    (graph F).edges.seq.length=δ F*(2*n F+(n F+1)*(2*n F+3*m F)) := by
  simp only [graph,hubs,rays,slots,groups,tokens,union_size,double_size,pairs_len,finite_size]
  exact ⟨rfl,rfl,rfl⟩

variable [DecidableEq I] [DecidableEq J]

def vacant (s : Token I → Bool) : Hub F → Bool
  | .inl v => !s v
  | .inr (c,_) => missing F s c

def free (s : Token I → Bool) (y : Right F) := vacant F s y.1

theorem lawful (s : Set (Token I) (Right F)) :
    IsSet (graph F) s ↔ ∀ y,free F s.1 y=false → s.2 y=false := by
  constructor
  · rintro h ⟨(v|⟨c,k⟩),j⟩ m
    · change (!s.1 v)=false at m
      have t : s.1 v=true := by simpa using m
      exact (h (.inl v,j)).resolve_left (by change s.1 v≠false; simp [t])
    · obtain ⟨p,a,u⟩ := (hit F s.1 c).mp m
      subst c
      exact (h (.inr (p,k),j)).resolve_left (by change s.1 (value F p)≠false;simp [u])
  intro h e
  by_cases a : s.1 ((graph F).fst e)=false
  · exact Or.inl a
  apply Or.inr
  apply h
  rcases e with ⟨(v|⟨p,k⟩),j⟩
  · change s.1 v≠false at a
    change (!s.1 v)=false
    cases z : s.1 v <;> simp_all
  · change s.1 (value F p)≠false at a
    apply (hit F s.1 (name p)).mpr
    exact ⟨p,rfl,by cases z : s.1 (value F p) <;> simp_all⟩

def degree (s : Token I → Bool) :=
  pop (tokens F).seq (fun x => !s x)+(n F+1)*pop (groups F).seq (missing F s)

theorem degree_count (s : Token I → Bool) :
    pop (graph F).right.seq (free F s)=δ F*degree F s := by
  change pop (pairs (hubs F) (finite (δ F))).seq (fun y => vacant F s y.1)=_
  rw [pop_first,finite_size,hubs,pop_union]
  change δ F*(pop (tokens F).seq (fun x => !s x)+
    pop (pairs (groups F) (finite (n F+1))).seq (fun x => missing F s x.1))=_
  rw [pop_first,finite_size]
  rfl

theorem power_sum :
    number (graph F)=powers (base F) (degree F) (allBits (tokens F)).seq := by
  rw [count_by_fiber (graph F) (free F) (lawful F)]
  change powers 2 _ (allBits (tokens F)).seq=_
  generalize (allBits (tokens F)).seq=xs
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    rw [powers,powers,ih,degree_count,Nat.pow_mul]
    rfl

#print axioms sizes
#print axioms power_sum
end MDFlow.Bip.Source
