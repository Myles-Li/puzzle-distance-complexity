-- SPDX-License-Identifier: MIT
-- 方块地址决定唯一交叉器。纵向折角处不能遇到其他线。
import MDBlocks
namespace MDGrid
open DirectedTRVB MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def findBlock (q : Block) : List (Crossing N) → Option (Crossing N)
  | [] => none
  | x::xs => if block N x=q then some x else findBlock q xs

def lookup (q : Block) := findBlock N q (crossings N).seq

theorem lookup_yes {x : Crossing N} {q : Block} :
    lookup N q=some x ↔ q=block N x := by
  have aux (l : List (Crossing N)) : findBlock N q l=some x ↔ q=block N x ∧ x∈l := by
    induction l with
    | nil => simp [findBlock]
    | cons y l ih =>
      rw [findBlock,List.mem_cons]
      split
      · rename_i eq
        constructor
        · intro e
          cases e
          exact ⟨eq.symm,.inl rfl⟩
        rintro ⟨a,_⟩
        exact congrArg some (block_inj N (eq.trans a))
      rename_i ne
      rw [ih]
      exact ⟨fun h => ⟨h.1,.inr h.2⟩,fun h =>
        ⟨h.1,h.2.resolve_left (fun e => ne (by rw [←e,h.1]))⟩⟩
  exact (aux _).trans (and_iff_left ((crossings N).every _))

namespace Rail

theorem meeting {a b : Rail T C} (ha : Legal N a) (hb : Legal N b)
    (same : atBlock N a=atBlock N b) (ne : a ≠ b) :
    ∃ x, atBlock N a=block N x ∧ a.vertical ≠ b.vertical := by
  have meet {v h : Pin T C} {s : Bool} {r i : Nat}
      (av : Legal N (.v v s r)) (bh : Legal N (.h h i))
      (eq : atBlock N (.v v s r)=atBlock N (.h h i)) :
      ∃ x, atBlock N (.v v s r)=block N x := by
    obtain ⟨ex,ey⟩ := Prod.mk.inj eq
    subst i; subst r
    have strict : row N h < row N v := by
      apply Nat.lt_of_le_of_ne av
      intro e
      have := row_inj N e
      subst h
      cases s <;> simp [Legal,between] at bh
    exact ⟨⟨(h,v,s),strict,bh⟩,rfl⟩

  cases a with
  | v e s r =>
    cases b with
    | v f t j =>
      obtain ⟨a,b⟩ := Prod.mk.inj same
      obtain ⟨m,n⟩ := col_inj N a
      exact False.elim (ne (by rw [m,n,b]))
    | h f k =>
      obtain ⟨x,eq⟩ := meet ha hb same
      exact ⟨x,eq,by simp [vertical]⟩
  | h e k =>
    cases b with
    | v f t j =>
      obtain ⟨x,eq⟩ := meet hb ha same.symm
      exact ⟨x,same.trans eq,by simp [vertical]⟩
    | h f j =>
      obtain ⟨a,b⟩ := Prod.mk.inj same
      exact False.elim (ne (by rw [row_inj N b,a]))

theorem pickup (x : Crossing N) (b : Bool) :
    lookup N (atBlock N (seat N x b)) = some x := (lookup_yes N).mpr (seat_at N _ _)

theorem miss {a : Rail T C} (h : lookup N (atBlock N a) = none) (x : Crossing N) :
    atBlock N a ≠ block N x := by
  intro eq
  rw [(lookup_yes N).mpr eq] at h
  contradiction

theorem zero_v {a : Rail T C} (h : Legal N a) (e : (atBlock N a).1=0) :
    ∃ f k, a=.v f false k ∧ col N f false=0 ∧ ¬ west N f=false := by
  cases a with
  | v f s k =>
    cases s with
    | false =>
      change col N f false=0 at e
      exact ⟨f,k,rfl,e,by simp [west,e,out_pos]⟩
    | true => exact False.elim (Nat.ne_of_gt (out_pos N f) e)
  | h f k =>
    change k=0 at e
    subst k
    simp [Legal,between] at h
    omega

end Rail
end MDGrid

