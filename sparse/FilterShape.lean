-- 方形区域、指定横向或纵向带以及单个大箱的精确格数。
import sparse.FilterCount
namespace Ticket
open SlideCore SharedGrid Freight SharedLine Rated
variable {n N i j M k b R s J W L a d r t u x y h : Nat} {p q : Cell}

theorem split_square (k : Nat) (f : Cell → Nat) :
    total (k*k) (fun i => f (square k i)) =
      total k (fun i => total k (fun j => f (i,j))) := split_rows k k f

theorem all_cells (k : Nat) : cells k (fun _ => True)=k*k := by
  unfold cells
  simp only [yes trivial,total_const,Nat.mul_one]

theorem one_site (hp : inside k p) : cells k (fun u => u=p)=1 := by
  rw [cells,←ExactShift.whole_spot hp 1]
  apply total_change
  intro i _
  dsimp only
  split
  · rename_i e;exact yes e
  rename_i e;exact no e

theorem row_cells (ik : i<k) : cells k (fun u => u.1=i)=k := by
  rw [cells,split_square k (fun u => indicator (u.1=i))]
  simp only [total_const,total_mul,point _ ik,Nat.mul_one]
theorem col_cells (ik : i<k) : cells k (fun u => u.2=i)=k := by
  rw [cells,split_square k (fun u => indicator (u.2=i))]
  simp only [point _ ik,total_const,Nat.mul_one]

theorem interval_size (fit : r*d=k) (v : i<r) :
    total k (fun x => indicator (x/d=i))=d := by
  rw [←fit,split_index]
  have e (a) : total d (fun j => indicator (block d a j/d=i))=d*indicator (a=i) := by
    rw [←total_const d (indicator (a=i))]
    exact total_change _ (fun j hj => by rw [bdiv hj])
  simp only [e,total_mul,point _ v,Nat.mul_one]

theorem region_cells (f : Pieces k h) (ih : i≤h) (hq : inside (f.row i) q) :
    cells k (fun p => f.reduce i p=q)=f.side i*f.side i := by
  rw [cells,split_square k (fun p => indicator (f.reduce i p=q))]
  have step (r t : Nat) : indicator (f.reduce i (r,t)=q) =
      indicator (r/f.side i=q.1)*indicator (t/f.side i=q.2) := by
    rw [←conjunction]
    exact same_indicator ⟨fun e => ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩,fun e => Prod.ext e.1 e.2⟩
  have a := interval_size (f.square _ ih) hq.1
  have b := interval_size (f.square _ ih) hq.2
  simp only [step,total_mul,b,Nat.mul_comm _ (f.side i),a]

#print axioms region_cells
end Ticket
