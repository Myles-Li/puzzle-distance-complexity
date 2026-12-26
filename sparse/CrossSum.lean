-- 自由余类的二维折叠只是双射。换序求和同时得到整箱、行、列的精确权重。
import sparse.CrossOffer
import sparse.FilterShape
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k D R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Cell} {U V : Cell → Prop}

open Rated (macroId minorId seats)
open Rated (Mesh cornerAt)

open SharedLine (transpose)

theorem cube_sum (sq : D*D=R) (k : Nat) (U : Cell → Prop) :
    total R (fun w => total (k*k) (fun c =>
      indicator (U (cube D (square k c) w)))) = cells (k*D) U := by
  subst R
  let g := fun i r j c => indicator (U (block D i r,block D j c))
  have former : total (D*D) (fun w => total (k*k) (fun c =>
      indicator (U (cube D (square k c) w)))) =
      total D (fun r => total D (fun c => total k (fun i => total k (fun j => g i r j c)))) := by
    rw [split_index]
    apply total_change
    intro r _
    apply total_change
    intro c hc
    rw [split_square k (fun p => indicator (U (cube D p (block D r c))))]
    simp only [cube,bdiv hc,bmod hc,g]
  have latter : cells (k*D) U =
      total k (fun i => total D (fun r => total k (fun j => total D (fun c => g i r j c)))) := by
    rw [cells,split_square (k*D) (fun p => indicator (U p)),split_index]
    apply total_change
    intro i _
    apply total_change
    intro r _
    rw [split_index]
  rw [former,latter]
  have swap (r : Nat) := transpose D k (fun c i => total k (fun j => g i r j c))
  simp only [swap]
  rw [transpose D k (fun r i => total D (fun c => total k (fun j => g i r j c)))]
  apply total_change
  intro i _
  apply total_change
  intro r _
  exact transpose D k (fun c j => g i r j c)

theorem face_sum (sq : D*D=R) (k : Nat) (U : Cell → Prop) :
    cells (k*D) (fun p => U (face D p))=R*cells k U := by
  rw [←cube_sum sq k,←total_const R (cells k U)]
  apply total_change
  intro i hi
  simp only [cube_face sq hi,cells]

theorem whole_band (sq : D*D=R) (ik : i<k) (r : Nat) :
    cells (k*D) (fun p => (Rated.Mixed.rot r (face D p)).1=i)=R*k ∧
    cells (k*D) (fun p => (Rated.Mixed.rot r (face D p)).2=i)=R*k := by
  unfold Rated.Mixed.rot
  by_cases e : r=0
  · simp only [if_pos e]
    rw [face_sum sq k (fun p => p.1=i),face_sum sq k (fun p => p.2=i),
      row_cells ik,col_cells ik];exact ⟨rfl,rfl⟩
  simp only [if_neg e]
  rw [face_sum sq k (fun p => p.1=i),face_sum sq k (fun p => p.2=i),
    row_cells ik,col_cells ik];exact ⟨rfl,rfl⟩

theorem whole_box (sq : D*D=R) (pk : inside k p) (r : Nat) :
    cells (k*D) (fun C => face D C=Rated.Mixed.rot r p)=R := by
  rw [face_sum sq k (fun C => C=Rated.Mixed.rot r p),one_site (Rated.Mixed.rot_inside pk r),
    Nat.mul_one]

#print axioms cube_sum
#print axioms whole_band
end Ticket.Fold

