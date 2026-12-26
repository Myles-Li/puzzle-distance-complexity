-- SPDX-License-Identifier: MIT
import LoopOddBound

/-!
三元组构造逐格印出的标签表恰为 2^m 张，端点差异恰为 3m。
与奇数阶任意双表的下界使用同一套计数对象。
-/
namespace LoopLock.Odd
open Choice PuzzleLogic SwitchCost
variable {I : Type} {ids : List I} {n : Int} {rows cols : List Int} {ρ c : I → Int}
    {x : (I → Bool) → Int → Int → Int} {U V A : Board}

theorem clean_index (clean : ThreeWay.Clean ids)
    {a b : Fin ids.length} (eq : ids.get a=ids.get b) : a=b := by
  induction ids with
  | nil => exact Fin.elim0 a
  | cons i is ih =>
    rcases a with ⟨j,hj⟩
    rcases b with ⟨k,hk⟩
    cases j <;> cases k
    · rfl
    · exact (clean.1 (List.mem_iff_get.mpr ⟨_,eq.symm⟩)).elim
    · exact (clean.1 (List.mem_iff_get.mpr ⟨_,eq⟩)).elim
    rw [List.get_cons_succ,List.get_cons_succ] at eq
    exact Fin.ext (congrArg Nat.succ (congrArg Fin.val (ih clean.2 eq)))

theorem index_bijection (clean : ThreeWay.Clean ids) (all : ∀ i, i∈ids) :
    ∃ pick : I → Fin ids.length, (∀ i, ids.get (pick i)=i) ∧ (∀ z, pick (ids.get z)=z) := by
  let f := fun i => Classical.choose (List.get_of_mem (all i))
  have at_i (i : I) : ids.get (f i)=i := Classical.choose_spec (List.get_of_mem (all i))
  exact ⟨f,at_i,fun z => clean_index clean (at_i _)⟩

theorem cube (h : ThreeWay.Spec n rows cols ρ c x) (clean : ThreeWay.Clean ids)
    (all : ∀ i, i∈ids)
    (u : Table n (puzzle n rows (x (off I))) U)
    (v : Table n (puzzle n rows (x (on I))) V) :
    ∃ draw : Bits ids.length → List Cell, Cube draw (Completions n U V) := by
  obtain ⟨pick,left,right⟩ := index_bijection clean all
  let F := fun z : Bits ids.length => fun i : I => z (pick i)
  let G := fun w : I → Bool => tableOf n (puzzle n rows (x w))
  have ok (w) : Table n (puzzle n rows (x w)) (G w) := tableOf_ok (h.perm w)
  refine ⟨fun z => printTable n (G (F z)),?_,?_,?_⟩
  · intro a b e
    have eq : Agrees n (G (F a)) (G (F b)) := print_eq.mp e
    have tab : Table n (puzzle n rows (x (F a))) (G (F b)) := by
      refine ⟨(ok _).1,?_⟩
      intro p hp
      rw [←eq _ ((h.perm _).valid _ hp)]
      exact (ok _).2 _ hp
    have bit := h.table_identifies tab (ok _)
    funext j
    have k := congrFun bit (ids.get j)
    simp [F,right] at k
    exact k
  · intro z
    exact ⟨G (F z),(h.tables U V u v _).mpr ⟨_,ok _⟩,rfl⟩
  rintro l ⟨A,a,rfl⟩
  obtain ⟨w,t⟩ := (h.tables U V u v A).mp a
  let z : Bits ids.length := fun j => w (ids.get j)
  have eq : F z=w := funext (fun i => congrArg w (left i))
  refine ⟨z,print_eq.mpr ?_⟩
  rw [eq]
  exact (ok w).unique (h.perm _) t

theorem sharp (h : ThreeWay.Spec n rows cols ρ c x) (clean : ThreeWay.Clean ids)
    (all : ∀ i, i∈ids) (r : ∀ w, ∃ s, Reaches n (puzzle n rows (x w)) s)
    (u : Table n (puzzle n rows (x (off I))) U)
    (v : Table n (puzzle n rows (x (on I))) V) :
    (∀ A, Both n U V A → Possible n A) ∧
    Number (Completions n U V) (2^ids.length) ∧
    ThreeWay.differences n U V=3*ids.length := by
  obtain ⟨_,b⟩ := cube h clean all u v
  exact ⟨fun _ a => h.reachable r u v a,b.countAll,h.endpoint_count clean all u v⟩

#print axioms clean_index
#print axioms cube
#print axioms sharp

end LoopLock.Odd
