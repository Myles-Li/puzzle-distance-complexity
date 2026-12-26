/-
SPDX-License-Identifier: MIT
把任意一条单调接近路线延长到 (2,2)，作四步局部旋转并撤销接近路线。
从起点或目标出发都可这样做，得到长度恰达最短解长的实际滑步路径。
-/
import TinyGate
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
open Geo.Basin.Mark
namespace Geo.Basin.Tiny
set_option maxHeartbeats 1350000
variable {n k l r p R : Nat} {s x y z : Normal n} {a b c d t : XY} {i j : Number n}
open Breadth
variable {u v w : Normal n}

def spin (a : XY) := swap (1,1) (1,2) (swap (2,1) (1,1) a)
def unspin (a : XY) := swap (2,1) (1,1) (swap (1,1) (1,2) a)

theorem unwind (p : XY) : unspin (spin p)=p := by simp only [unspin,spin,swap_twice]
theorem wind (p : XY) : spin (unspin p)=p := by simp only [unspin,spin,swap_twice]

theorem spun (n : Nat) : tiny n=image spin (rowGoal n) := arrange n
theorem unspun (n : Nat) : image unspin (tiny n)=rowGoal n := by
  rw [spun]
  exact Prod.ext (funext fun _ => unwind _) (unwind _)

theorem spin_away (p) (h : Quad p) : spin p=p := by
  have a : p≠(2,1) := by intro e;rw [e] at h;simp [Quad] at h
  have b : p≠(1,1) := by intro e;rw [e] at h;simp [Quad] at h
  have c : p≠(1,2) := by intro e;rw [e] at h;simp [Quad] at h
  simp [spin,swap,a,b,c]

theorem unspin_away (p) (h : Quad p) : unspin p=p := by
  have e := unwind p
  rw [spin_away _ h] at e
  exact e

theorem lap_result (ok : Filled n x) (center : x.2=(2,2)) : lap4 x=image unspin x := by
  refine Prod.ext ?_ ?_
  · funext i
    have apart := ok.1.apart i
    rw [center] at apart
    by_cases a : x.1 i=(1,1)
    · simp only [lap4,lap3,lap2,lap1,image,Belt.next,scatter,a,center]
      decide
    by_cases b : x.1 i=(1,2)
    · simp only [lap4,lap3,lap2,lap1,image,Belt.next,scatter,b,center]
      decide
    by_cases c : x.1 i=(2,1)
    · simp only [lap4,lap3,lap2,lap1,image,Belt.next,scatter,c,center]
      decide
    simp [lap4,lap3,lap2,lap1,image,Belt.next,scatter,a,b,c,apart,unspin,swap]
  change (2,2)=unspin x.2
  rw [center]
  decide

theorem spin_path (ok : Filled n x) (center : x.2=(2,2)) :
    Walk (RealEdge n) x 4 (image unspin x) := by
  obtain ⟨e,f,g,h⟩ := laps ok center
  rw [←lap_result ok center]
  exact .snoc (.snoc (.snoc (.snoc .root e) f) g) h

theorem unspin_path (ok : Filled n x) (center : x.2=(2,2)) :
    Walk (RealEdge n) x 4 (image spin x) := by
  have spot := ok.1.blank
  rw [center] at spot
  have a : InBoard n (1,1) := by simp [InBoard] at spot ⊢;omega
  have b : InBoard n (2,1) := by simp [InBoard] at spot ⊢;omega
  have c : InBoard n (1,2) := by simp [InBoard] at spot ⊢;omega
  have good : Filled n (image spin x) := abstract_filled (abstract_filled ok b a) a c
  have anchor : (image spin x).2=(2,2) := by change spin x.2=_;rw [center];decide
  have eq : image unspin (image spin x)=x :=
    Prod.ext (funext fun _ => unwind _) (unwind _)
  have p := reverse_path (spin_path good anchor)
  rw [eq] at p
  exact p

theorem straight (path : Walk (RealEdge n) x k y)
    (cost : level x.2=level y.2+(k:Int)) (endpt : Quad y.2) :
    Along n Quad x k y := by
  induction path with
  | root => exact .start endpt
  | @snoc k u v p e ih =>
    have low := level_upper (reverse_path p)
    have unit := e.2.2.1
    unfold Adj at unit
    unfold level at low cost
    exact .step (ih (by unfold level;omega) (by unfold Quad at endpt ⊢;omega)) e endpt

theorem extend_ray (origin : Filled n x) (home : x.2=(rowGoal n).2)
    (p : Ray false x y) :
    ∃ k l u, Along n Quad x k y ∧ Along n Quad y l u ∧ u.2=(2,2) ∧ k+l=D n := by
  obtain ⟨spot,_,k,path,cost⟩ := p
  have ok := walk_full origin path
  have bound := ok.1.blank
  have center : InBoard n (2,2) := by simp only [Quad,InBoard] at spot bound ⊢;omega
  have safe (v : XY) (h : md y.2 v+md v (2,2)=md y.2 (2,2)) : Quad v := by
    simp only [md,Quad] at h spot ⊢
    omega
  obtain ⟨u,endpt,b⟩ := travel ok center safe
  refine ⟨k,_,u,straight path cost spot,b,endpt,?_⟩
  rw [home] at cost
  simp only [rowGoal,level,md,D,Quad] at cost spot ⊢
  omega

theorem return_lap (big : 3≤n) (p : Walk (RealEdge n) (tiny n) (D n) x)
    (center : x.2=(2,2)) : Walk (RealEdge n) (lap4 x) (D n) (rowGoal n) := by
  have len : level (tiny n).2=level x.2+↑(D n) := by
    rw [corner big,center]
    simp only [level,D,rowGoal];omega
  have a := straight p len (by rw [center];simp [Quad])
  have ok := walk_full (solved big).1 p
  have acted := spin_path ok center
  have q := a.returning (walk_full ok acted)
    (fun _ _ e => swap_inj.mp (swap_inj.mp e)) unspin_away
  rw [unspun] at q
  rw [lap_result ok center]
  exact q

#print axioms extend_ray
#print axioms return_lap
#print axioms unspin_path
end Geo.Basin.Tiny
