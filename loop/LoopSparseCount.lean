-- 链长按真实变量子句对计。与一个完全不绕行、末尾单列全部子句的序相比来求精确点数。
import LoopSparseEnum
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow)
open LoopLock.Network LoopLock.SAT.Node

def skip (f : Formula) (_ : Nat) : Nat := f.vars
def plain (f : Formula) : List Node :=
  ordered f (fun _ => true) (skip f) ++ (nums f.clauses).map C

theorem clauses_uniq (xs : List Nat) (d : uniq xs) : uniq (xs.map C) := by
  induction xs with
  | nil => exact True.intro
  | cons j xs ih =>
    rw [List.map_cons,uniq]
    refine ⟨?_,ih d.2⟩
    intro h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    cases e; exact d.1 m

theorem plain_enum (f : Formula) : Enumeration (live f) (plain f) := by
  have e := ordered_enum f (fun _ => true) (skip f)
  rw [plain]
  constructor
  · refine uniq_cat.mpr ⟨e.diff,clauses_uniq _ (nums_uniq _),?_⟩
    intro i a b
    obtain ⟨j,_,t⟩ := List.mem_map.mp b
    subst i
    rw [e.mem] at a
    exact Nat.lt_irrefl _ a.1
  · intro p
    rw [mem_cat,e.mem,List.mem_map]
    cases p <;> simp [orderDom,skip,nums_mem,live]

theorem body_skip (f : Formula) {i : Nat} (hi : i<f.vars) (k : Nat) :
    (body f (skip f) i k).length=3*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [body,List.length_append,ih,piece,if_neg (by unfold skip; omega)]
    simp; omega

theorem row_skip (f : Formula) {i : Nat} (hi : i<f.vars) :
    (row f (fun _ => true) (skip f) i).length=3*span f i+3 := by
  simp [row,core,body_skip f hi]

theorem through_skip (f : Formula) {k : Nat} (hk : k≤f.vars) :
    ((through f (fun _ => true) (skip f) k).length : Int)=
      3*slotsUsed f k + 4*(k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := ih (by omega)
    rw [through,List.length_append,List.length_append,row_skip f (by omega)]
    have step : slotsUsed f (k+1)=(span f k : Int)+slotsUsed f k := rfl
    rw [step]
    simp only [List.length_cons,List.length_nil]
    omega

theorem full_count {f : Formula} {xs : List Node} (a : Enumeration (live f) xs) :
    (xs.length : Int)=3*slotsUsed f f.vars+4*(f.vars : Int)+(f.clauses : Int)+1 := by
  have e := plain_enum f
  have u := uniq_size a.diff (fun i hi => (e.mem i).mpr ((a.mem i).mp hi))
  have v := uniq_size e.diff (fun i hi => (a.mem i).mpr ((e.mem i).mp hi))
  rw [Nat.le_antisymm u v,plain,List.length_append,List.length_map,nums_len,
    ordered,List.length_cons]
  have t := through_skip f (Nat.le_refl _)
  omega

theorem full_bound {f : Formula} {xs : List Node} (a : Enumeration (live f) xs)
    (small : narrow f) : xs.length≤10*f.clauses+4*f.vars+1 := by
  have u := full_count a
  have b := slot_cap small
  omega

#print axioms full_count
#print axioms full_bound
end LoopLock.Sparse
