/-
SPDX-License-Identifier: MIT
一般初盘的可达性。先完成一次带补偿的对角空格净交换，
再实现固定空格的偶置换。最后回到 RealEdge 上的实际可达关系。
-/
import HorizontalMap
import AxisReady
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 850000
variable {n p : Nat}

def dropBlank (n : Nat) (z : Pos) :=
  swap (1,2) (2,1) (swap (1,1) ((n:Int),(n:Int)) z)

def undo (n : Nat) (z : Pos) :=
  swap (1,1) ((n:Int),(n:Int)) (swap (1,2) (2,1) z)

theorem undo_drop (n : Nat) (z : Pos) : undo n (dropBlank n z)=z := by
  simp only [undo,dropBlank,swap_twice]

theorem drop_corner (hn : 5≤n) : dropBlank n (1,1)=((n:Int),(n:Int)) := by
  have h : (n:Int)≠1 := by omega
  simp [dropBlank,swap,h]

theorem seed (hn : 5≤n) :
    Arrive n (start n) (image (dropBlank n) (start n)) ∧ Even n (undo n) := by
  have bounds : SlideCore.fits n (0,0) n n := by simp [SlideCore.fits,hn]
  have hs : InBoard n (1,1) := by simp [InBoard]; omega
  have ht : InBoard n ((n:Int),(n:Int)) := by simp [InBoard]; omega
  have hu : InBoard n (1,2) := by simp [InBoard]; omega
  have hv : InBoard n (2,1) := by simp [InBoard]; omega
  have st : (1,1)≠((n:Int),(n:Int)) := by simp; omega
  have su : ((1,1):Pos)≠(1,2) := by decide
  have sv : ((1,1):Pos)≠(2,1) := by decide
  have tu : ((n:Int),(n:Int))≠(1,2) := by simp; omega
  have tv : ((n:Int),(n:Int))≠(2,1) := by simp; omega
  have uv : ((1,2):Pos)≠(2,1) := by decide
  have jump := SlideCore.local_transport.1 id bounds (cell_ok hs) (cell_ok ht)
    (cell_ok hu) (cell_ok hv) (cell_ne hs ht st) (cell_ne hs hu su)
    (cell_ne hs hv sv) (cell_ne ht hu tu) (cell_ne ht hv tv) (cell_ne hu hv uv)
  have color : SlideCore.sameColor (cell (1,1)) (cell ((n:Int),(n:Int))) := by
    simp [SlideCore.sameColor,SlideCore.dist,cell]
    omega
  rw [SlideCore.jump,if_pos color] at jump
  refine ⟨physical_pair (start_filled (by omega)) hs ht hu hv jump,?_⟩
  exact ⟨2,_,((Word.nil.push hu hv uv).push hs ht st),rfl,fun _ _ => rfl⟩

theorem reach_with_coverage (h : Size n p) :
    Arrive n (start n) (goal n p) := by
  have hn := h.large
  obtain ⟨first,inverse⟩ := seed (n:=n) (by omega)
  let finalMap := fun z => send n p (undo n z)
  have rest : Even n finalMap := inverse.join (even_send h)
  have fixed : finalMap (image (dropBlank n) (start n)).2 =
      (image (dropBlank n) (start n)).2 := by
    simp only [finalMap,image,start,undo_drop,corner h]
    exact (drop_corner (by omega)).symm
  have eq : image finalMap (image (dropBlank n) (start n))=goal n p := by
    apply Prod.ext
    · funext i
      simp only [finalMap,image,start,goal,undo_drop]
    · simp only [finalMap,image,start,goal,undo_drop,corner h]
  rw [←eq]
  exact first.join (rest.execute (by omega) first.1 fixed)

theorem reach (h : Size n p) :
    ∃ k, Walk (RealEdge n) (start n) k (goal n p) := (reach_with_coverage h).2

theorem standard_goal (h : Size n p) :
    Proper n (goal n p).1 (goal n p).2 ∧
    (goal n p).2=((n:Int),(n:Int)) ∧
    ∀ z, InBoard n z → z≠((n:Int),(n:Int)) → ∃ i, (goal n p).1 i=z :=
  ⟨goal_ok h,rfl,(reach_with_coverage h).1.2⟩

#print axioms reach
#print axioms standard_goal
#print axioms true_cost
#print axioms prefix_ready
end OptimalSearch.Sliding.Hard
