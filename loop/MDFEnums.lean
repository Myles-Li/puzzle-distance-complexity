-- SPDX-License-Identifier: MIT
-- 从有限枚举显式生成本构造所需的布尔双份、和、选项及自然数区间。
import MDFOpened
namespace MDFlow
open DirectedTRVB
variable {A B : Type}

def double (xs : Enum A) : Enum (A × Bool) where
  seq := gather (fun x => [(x,false),(x,true)]) xs.seq
  every := by
    rintro ⟨x,b⟩
    exact mem_gather.mpr ⟨x,xs.every x,by cases b <;> simp⟩
  clean := by
    refine apart_gather xs.clean (fun p => some p.1) (by intro i; simp [Apart]) ?_
    intro x p m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h <;> subst p <;> rfl

def union (xs : Enum A) (ys : Enum B) : Enum (Sum A B) where
  seq := xs.seq.map Sum.inl ++ ys.seq.map Sum.inr
  every := by
    intro p
    apply mem_plus.mpr
    cases p with
    | inl x => exact Or.inl (List.mem_map.mpr ⟨x,xs.every x,rfl⟩)
    | inr y => exact Or.inr (List.mem_map.mpr ⟨y,ys.every y,rfl⟩)
  clean := by
    refine apart_join (apart_image xs.clean (fun _ _ => Sum.inl.inj))
      (apart_image ys.clean (fun _ _ => Sum.inr.inj)) ?_
    intro i h m
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,_,e⟩ := List.mem_map.mp m
    contradiction

def optional (xs : Enum A) : Enum (Option A) where
  seq := none :: xs.seq.map some
  every := by
    intro p
    cases p with
    | none => exact List.mem_cons_self _ _
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,xs.every x,rfl⟩)
  clean := ⟨by simp,apart_image xs.clean (fun _ _ => Option.some.inj)⟩

def finite : (n : Nat) → Enum (Fin n)
  | 0 => ⟨[],fun i => Fin.elim0 i,trivial⟩
  | n+1 =>
    { seq := 0 :: (finite n).seq.map Fin.succ
      every := by
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact List.mem_cons_self _ _
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,(finite n).every j,rfl⟩)
      clean := by
        refine ⟨?_,apart_image (finite n).clean ?_⟩
        · intro h
          obtain ⟨i,_,e⟩ := List.mem_map.mp h
          have v := congrArg Fin.val e
          change i.val+1=0 at v
          omega
        · intro i j e
          apply Fin.ext
          have v := congrArg Fin.val e
          change i.val+1=j.val+1 at v
          omega }

theorem double_size (xs : Enum A) : (double xs).seq.length=2*xs.seq.length :=
  len_gather (f:=fun x => [(x,false),(x,true)]) xs.seq (fun _ => rfl)

theorem union_size (xs : Enum A) (ys : Enum B) :
    (union xs ys).seq.length=xs.seq.length+ys.seq.length := by simp [union]

theorem optional_size (xs : Enum A) : (optional xs).seq.length=xs.seq.length+1 := by simp [optional]

theorem finite_size (n : Nat) : (finite n).seq.length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finite,ih]

#print axioms finite_size
end MDFlow
