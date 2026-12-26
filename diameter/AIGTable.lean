-- SPDX-License-Identifier: MIT
-- 公式定义用 valueAt 描述电路值。实际求值用两张门表逐轮计算，
-- 轮数取门数，不按输入携带的深度数值循环，不展开共享子电路。
import RibbonRoot
import RibbonCount
namespace AIG.Table
open FormulaCompile DirectedTRVB
variable {I G : Type} {d : Circuit I G} (l : Layers d) (x : I → Bool)

theorem leaves (n : Nat) (g : G)
    (bad : valueAt d x (n+1) (.inr g) ≠ assignment l x (.inr g)) :
    (valueAt d x n (d.left g).1 ≠ assignment l x (d.left g).1) ∨
    (valueAt d x n (d.right g).1 ≠ assignment l x (d.right g).1) := by
  by_cases h : valueAt d x n (d.left g).1 = assignment l x (d.left g).1
  · right
    intro e
    apply bad
    rw [valueAt,computes l x,wire_eq _ h,wire_eq _ e]
  exact Or.inl h

theorem long_chain (n : Nat) (v : Wire I G)
    (bad : valueAt d x n v ≠ assignment l x v) :
    ∃ gs : List G, Apart gs ∧ gs.length=n+1 ∧ ∀ g∈gs, l.level g < height l.level v := by
  induction n generalizing v with
  | zero =>
    cases v with
    | inl i => exact False.elim (bad (by simp [assignment,valueAt]))
    | inr g => exact ⟨[g],by simp [Apart],rfl,by simp [height]⟩
  | succ n ih =>
    cases v with
    | inl i => exact False.elim (bad (by simp [assignment,valueAt]))
    | inr g =>
      have climb (v : Wire I G) (gt : height l.level v ≤ l.level g)
          (ne : valueAt d x n v ≠ assignment l x v) :
          ∃ gs : List G, Apart gs ∧ gs.length=n+1+1 ∧
          ∀ t∈gs, l.level t < height l.level (.inr g : Wire I G) := by
        obtain ⟨gs,ok,sz,less⟩ := ih v ne
        have skip : g ∉ gs := fun h => Nat.not_lt_of_le gt (less _ h)
        refine ⟨g::gs,⟨skip,ok⟩,congrArg Nat.succ sz,?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl|h
        · exact Nat.lt_succ_self _
        exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (less _ h)) gt)
      exact (leaves l x n g bad).elim (climb _ (l.first g)) (climb _ (l.second g))

theorem settle_at_count (gs : Enum G) :
    valueAt d x gs.seq.length = assignment l x := by
  funext v
  apply Decidable.byContradiction
  intro bad
  obtain ⟨ys,ok,sz,_⟩ := long_chain l x _ v bad
  have bound := RibbonLayout.Drawing.within_count ok (fun t _ => gs.every t)
  omega


abbrev Row (G : Type) := List (G × Bool)
variable [DecidableEq G]

def find (g : G) : Row G → Bool
  | [] => false
  | (t,b)::r => if t=g then b else find g r

def read (x : I → Bool) (r : Row G) : Wire I G → Bool
  | .inl i => x i
  | .inr g => find g r

def pack (gs : Enum G) (v : G → Bool) := gs.seq.map (fun g => (g,v g))

def rows (d : Circuit I G) (gs : Enum G) (x : I → Bool) : Nat → Row G
  | 0 => pack gs (fun _ => false)
  | n+1 =>
    let previous := rows d gs x n
    let w := read x previous
    pack gs (fun g => val w (d.left g) && val w (d.right g))

theorem find_map (v : G → Bool) (ys : List G) (g : G) (h : g∈ys) :
    find g (ys.map (fun t => (t,v t))) = v g := by
  induction ys with
  | nil => contradiction
  | cons t ys ih =>
    rw [List.map_cons,find]
    split
    · subst t; rfl
    · rename_i ne
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))

theorem find_pack (v : G → Bool) (gs : Enum G) (g : G) :
    find g (pack gs v) = v g := find_map v gs.seq g (gs.every _)

theorem rows_len (d : Circuit I G) (gs : Enum G) (x : I → Bool) (n : Nat) :
    (rows d gs x n).length = gs.seq.length := by
  cases n <;> simp [rows,pack]

theorem agree (d : Circuit I G) (gs : Enum G) (x : I → Bool) (n : Nat) :
    read x (rows d gs x n) = valueAt d x n := by
  induction n with
  | zero =>
    funext v
    cases v <;> simp [read,rows,find_pack,valueAt]
  | succ n ih =>
    funext v
    cases v with
    | inl i => rfl
    | inr g => simp only [read,rows,find_pack,ih,valueAt]

def table (d : Circuit I G) (gs : Enum G) (x : I → Bool) :=
  read x (rows d gs x gs.seq.length)

def lifted (d : Circuit I G) (gs : Enum G) (x : I → Bool) :=
  FormulaCompile.lift (cnf d) (table d gs x)

theorem table_ok (gs : Enum G) :
    table d gs x = assignment l x := (agree _ _ _ _).trans (settle_at_count l x gs)

theorem lifted_ok (gs : Enum G) :
    lifted d gs x = liftInputs l x := congrArg (FormulaCompile.lift _) (table_ok l x gs)


-- 按线性表查找时，逐次统计参与相等比较的门编号数，左右两个输入均计。
def probes (g : G) : Row G → Nat
  | [] => 0
  | (t,_)::r => if t=g then 1 else 1+probes g r

def look (r : Row G) : Wire I G → Nat
  | .inl _ => 0
  | .inr g => probes g r

def load (d : Circuit I G) (r : Row G) : List G → Nat
  | [] => 0
  | g::gs => look r (d.left g).1 + look r (d.right g).1 + load d r gs

def cost (d : Circuit I G) (gs : Enum G) (x : I → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => cost d gs x n + load d (rows d gs x n) gs.seq

theorem probes_le (g : G) (r : Row G) : probes g r ≤ r.length := by
  induction r with
  | nil => exact Nat.le_refl _
  | cons u r ih =>
    obtain ⟨t,b⟩ := u
    rw [probes,List.length_cons]
    split <;> omega

theorem look_le (r : Row G) (v : Wire I G) : look r v ≤ r.length := by
  cases v with
  | inl => exact Nat.zero_le _
  | inr g => exact probes_le g r

theorem load_le (d : Circuit I G) (r : Row G) (xs : List G) :
    load d r xs ≤ xs.length*(2*r.length) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons g xs ih =>
    rw [load,List.length_cons,Nat.succ_mul]
    have a := look_le r (d.left g).1
    have b := look_le r (d.right g).1
    omega

theorem cost_le (d : Circuit I G) (gs : Enum G) (x : I → Bool) (n : Nat) :
    cost d gs x n ≤ n*(gs.seq.length*(2*gs.seq.length)) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := load_le d (rows d gs x n) gs.seq
    rw [rows_len] at h
    rw [cost,Nat.succ_mul]
    exact Nat.add_le_add ih h

end AIG.Table

namespace AIG.Frame
open DirectedTRVB Bosboom ArcNet
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    {f : Network B} {φ : Vertex I G → B}

def buildTable (p : Program d is gs z f φ) (x : I → Bool) :=
  DirectedTRVB.build (data p) (collapsed f φ (anchor z)) true (x z) (fun _ => 0)
    (Cubic.insert (realizedK p (anchor z) (Table.lifted d gs x)))

theorem buildTable_ok (l : Layers d) (p : Program d is gs z f φ) (x : I → Bool) :
    buildTable p x = build l p x := by rw [buildTable,Table.lifted_ok l,build]
end AIG.Frame
#print axioms AIG.Frame.buildTable_ok
#print axioms AIG.Table.cost_le
#print axioms AIG.Table.lifted_ok


