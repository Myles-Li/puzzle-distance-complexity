/-
SPDX-License-Identifier: MIT
整盘旋转 180 度，同时按旋转后的目标格重新编号。Fin 从零开始，
索引 a 表示题面数字 a+1，目标格为第 a/n+1 行、第 a%n+1 列。
-/
import RelativePot
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard
namespace Belt.Reversed
set_option maxHeartbeats 900000
variable {n M : Nat} {z w : Pos}

abbrev Number (n : Nat) := Fin (n*n-1)
abbrev Normal (n : Nat) := Box (Number n)

def mirror (n : Nat) (z : Pos) : Pos := ((n:Int)+1-z.1,(n:Int)+1-z.2)
def cell (n : Nat) (a : Number n) : Pos := ((a.val/n : Nat)+1,(a.val%n : Nat)+1)
def rowGoal (n : Nat) : Normal n := (cell n,(n,n))

theorem twice (n : Nat) (z : Pos) : mirror n (mirror n z)=z := by
  apply Prod.ext <;> simp only [mirror] <;> omega

theorem mirror_inj (n : Nat) {z w : Pos} (e : mirror n z=mirror n w) : z=w := by
  have k := congrArg (mirror n) e
  rwa [twice,twice] at k

theorem mirror_box (a : InBoard n z) : InBoard n (mirror n z) := by
  simp only [InBoard,mirror] at *
  omega

theorem mirror_step (n : Nat) (a : Adj z w) : Adj (mirror n z) (mirror n w) := by
  simp only [Adj,mirror] at *
  omega

theorem origin_to_goal (n : Nat) : mirror n (1,1)=((n:Int),(n:Int)) := by
  simp [mirror]

theorem cell_inside (n : Nat) (a : Number n) :
    InBoard n (cell n a) ∧ cell n a≠((n:Int),(n:Int)) := by
  have hn : 0<n := by cases n <;> simp at *; exact Fin.elim0 a
  have cap := a.isLt
  have row := Nat.div_lt_of_lt_mul (show a.val < n*n by omega)
  have col := Nat.mod_lt a.val hn
  have nr := Int.ofNat_nonneg (a.val/n)
  have eq := Nat.div_add_mod a.val n
  constructor
  · simp only [InBoard,cell]
    omega
  · intro h
    have endRow : a.val/n+1=n := by
      have := congrArg Prod.fst h
      simp only [cell] at this
      omega
    have endCol : a.val%n+1=n := by
      have := congrArg Prod.snd h
      simp only [cell] at this
      omega
    have full := congrArg (fun x => n*x) endRow
    dsimp only at full
    rw [Nat.mul_succ] at full
    omega

theorem cell_inj (n : Nat) (a b : Number n) (eq : cell n a=cell n b) : a=b := by
  have r : a.val/n = b.val/n := by
    have := congrArg Prod.fst eq
    simp only [cell] at this
    omega
  have c : a.val%n = b.val%n := by
    have := congrArg Prod.snd eq
    simp only [cell] at this
    omega
  have k := Nat.div_add_mod a.val n
  rw [r,c,Nat.div_add_mod] at k
  exact Fin.ext k.symm

def original (n : Nat) (a : Number n) : Tile n :=
  ⟨mirror n (cell n a),mirror_box (cell_inside n a).1,by
    intro h
    have e := congrArg (mirror n) h
    rw [twice,origin_to_goal] at e
    exact (cell_inside n a).2 e⟩

def offset (n : Nat) (z : Pos) := n*(z.1-1).toNat + (z.2-1).toNat

theorem valid_offset (inb : InBoard n z) (off : z≠((n:Int),(n:Int))) :
    offset n z < n*n-1 := by
  unfold InBoard at inb
  let r := (z.1-1).toNat
  let c := (z.2-1).toNat
  have hn : 0<n := by omega
  have rv : (r:Int)=z.1-1 := Int.toNat_of_nonneg (by omega)
  have cv : (c:Int)=z.2-1 := Int.toNat_of_nonneg (by omega)
  have rows : r+1≤n := by omega
  have extent := Nat.mul_le_mul_left n rows
  rw [Nat.mul_succ] at extent
  change n*r+c<n*n-1
  apply Classical.byContradiction
  intro high
  have full : n*n≤n*(r+1) := by rw [Nat.mul_succ]; omega
  have lastR : n≤r+1 := Nat.le_of_mul_le_mul_left full hn
  have lastC : n≤c+1 := by omega
  apply off
  apply Prod.ext <;> dsimp only <;> omega

def number (n : Nat) (i : Tile n) : Number n :=
  ⟨offset n (mirror n i.val),valid_offset (mirror_box i.property.1)
    (fun e => i.property.2 (mirror_inj n (e.trans (origin_to_goal n).symm)))⟩

theorem place (n : Nat) (i : Tile n) : cell n (number n i)=mirror n i.val := by
  have bound := mirror_box (n:=n) i.property.1
  unfold InBoard at bound
  have hn : 0<n := by omega
  have rv : (((mirror n i.val).1-1).toNat:Int)=(mirror n i.val).1-1 :=
    Int.toNat_of_nonneg (by omega)
  have cv : (((mirror n i.val).2-1).toNat:Int)=(mirror n i.val).2-1 :=
    Int.toNat_of_nonneg (by omega)
  have lower : ((mirror n i.val).2-1).toNat < n := by omega
  simp only [cell,number,offset,Nat.mul_add_div hn,Nat.mul_add_mod,
    Nat.div_eq_of_lt lower,Nat.mod_eq_of_lt lower]
  apply Prod.ext <;> dsimp only <;> omega

theorem orig_number (n : Nat) (i : Tile n) : original n (number n i)=i := by
  apply Subtype.eq
  change mirror n (cell n (number n i))=_
  rw [place,twice]

theorem number_orig (n : Nat) (a : Number n) : number n (original n a)=a := by
  apply cell_inj n
  rw [place]
  exact twice _ _

theorem original_inj (n : Nat) (a b : Number n) (eq : original n a=original n b) : a=b := by
  rw [←number_orig n a,eq,number_orig]

theorem number_inj (n : Nat) (a b : Tile n) (eq : number n a=number n b) : a=b := by
  rw [←orig_number n a,eq,orig_number]

theorem all_indices (i : Fin M) : i ∈ indices M := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ M ih =>
    rw [indices]
    cases i using Fin.cases with
    | zero => simp
    | succ i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,ih i,rfl⟩)

instance decideNormal (n : Nat) : DecidableEq (Normal n) :=
  decideBoard (indices (n*n-1)) all_indices

def adjacent (n : Nat) := neighbors n (indices (n*n-1))

theorem standard_edges (n : Nat) : Enumerates (RealEdge n) (adjacent n) :=
  enumerates n _ all_indices

#print axioms orig_number
#print axioms number_orig
#print axioms standard_edges
end Belt.Reversed
