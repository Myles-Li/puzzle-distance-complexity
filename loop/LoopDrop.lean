-- 删除一个点使覆盖段数至多加一，删除序首不增加段数。对整批连接点迭代。
import LoopPair
namespace LoopLock.Compare
open LoopLock.SumGraph

def cut (u : Int) : List Int → List Int
  | [] => []
  | v::vs => if u=v then vs else v::cut u vs

theorem cut_mem {u v : Int} {pi : List Int} (d : distinct pi) :
    v ∈ cut u pi ↔ v ∈ pi ∧ v≠u := by
  induction pi with
  | nil => simp [cut]
  | cons x xs ih =>
    rw [cut,List.mem_cons]
    by_cases e : u=x
    · subst x; rw [if_pos rfl]
      constructor
      · intro h; exact ⟨Or.inr h,fun t => d.1 (t ▸ h)⟩
      · rintro ⟨a,b⟩; exact a.resolve_left b
    · rw [if_neg e,List.mem_cons,ih d.2]
      constructor
      · rintro (a|⟨a,b⟩)
        · subst x; exact ⟨Or.inl rfl,Ne.symm e⟩
        · exact ⟨Or.inr a,b⟩
      · rintro ⟨a|a,b⟩
        · exact Or.inl a
        · exact Or.inr ⟨a,b⟩

theorem cut_diff {pi : List Int} (d : distinct pi) (u : Int) : distinct (cut u pi) := by
  induction pi with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [cut]
    split
    · exact d.2
    · exact ⟨fun m => d.1 ((cut_mem d.2).mp m).1,ih d.2⟩

theorem cut_bound (es : List Slot) (u : Int) (pi : List Int) :
    pieces es (cut u pi) ≤ pieces es pi+1 := by
  induction pi with
  | nil => exact Nat.le_succ _
  | cons x xs ih =>
    rw [cut,pieces_cons]
    split
    · omega
    · rw [pieces_cons]
      cases xs with
      | nil => simp [rise,cut]; omega
      | cons y ys =>
        by_cases e : u=y
        · rw [cut,if_pos e,pieces_cons es y]
          have a := rise_le es x ys
          omega
        · rw [cut,if_neg e] at ih ⊢
          simp only [rise]
          omega

def removeAll : List Int → List Int → List Int
  | [], pi => pi
  | u::us, pi => removeAll us (cut u pi)

theorem remove_mem {us pi : List Int} (d : distinct pi) (x : Int) :
    x ∈ removeAll us pi ↔ x ∈ pi ∧ x ∉ us := by
  induction us generalizing pi with
  | nil => simp [removeAll]
  | cons u us ih =>
    rw [removeAll,ih (cut_diff d u),cut_mem d]
    simp [and_assoc]

theorem remove_diff {pi : List Int} (d : distinct pi) (us : List Int) :
    distinct (removeAll us pi) := by
  induction us generalizing pi with
  | nil => exact d
  | cons u _ ih => exact ih (cut_diff d u)

theorem remove_bound (es : List Slot) (us pi : List Int) :
    pieces es (removeAll us pi) ≤ pieces es pi+us.length := by
  induction us generalizing pi with
  | nil => exact Nat.le_refl _
  | cons u us ih =>
    rw [removeAll,List.length_cons]
    have a := cut_bound es u pi
    have b := ih (cut u pi)
    omega

theorem remove_first (es : List Slot) (u : Int) (us pi : List Int) :
    pieces es (removeAll (u::us) (u::pi)) ≤ pieces es (u::pi)+us.length := by
  rw [removeAll,cut,if_pos rfl,pieces_cons]
  have t := remove_bound es us pi
  omega

theorem drop_order {vs pi rest us : List Int} (ord : Order vs pi)
    (e : ∀ i, i ∈ rest ↔ i ∈ vs ∧ i ∉ us) :
    Order rest (removeAll us pi) := by
  refine ⟨remove_diff ord.diff _,?_⟩
  intro i; rw [remove_mem ord.diff,ord.members,e]

theorem pieces_eq {es fs : List Slot} {pi : List Int}
    (e : ∀ i j, i ∈ pi → j ∈ pi → (adjacent es i j ↔ adjacent fs i j)) :
    pieces es pi=pieces fs pi := by
  induction pi with
  | nil => rfl
  | cons x xs ih =>
    have into : ∀ i, i ∈ xs → i ∈ x::xs := fun _ h => List.mem_cons.mpr (Or.inr h)
    rw [pieces_cons,pieces_cons,ih (fun _ _ h k => e _ _ (into _ h) (into _ k))]
    cases xs with
    | nil => rfl
    | cons y ys =>
      have a := e x y (List.mem_cons_self _ _) (into _ (List.mem_cons_self _ _))
      simp [rise,gap,a]

#print axioms remove_bound
#print axioms remove_first
end LoopLock.Compare
