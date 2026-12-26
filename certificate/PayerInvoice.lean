-- SPDX-License-Identifier: MIT
-- 把一个入口运动中指定的末四步前后切开，并保持三段实际滑步的总费用。
import PayerBreak
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
open Nest
variable {n q k : Nat} {G : LocalGate n q k} {u x y : Normal n}
  {a b c f g t : Flow} {z : XY} {i : Fin k} {l : Number n}

def fee (u : Normal n) (f : Flow) :=
  total ((labels n).map (fun α => (f (u.1 α)).cost))

theorem fee_add (step : ∀ α,y.1 α=(a (x.1 α)).pos) (b : Flow) :
    fee x (compose a b)=fee x a+fee y b := by
  have eq : (fun α => (compose a b (x.1 α)).cost) =
      (fun α => (a (x.1 α)).cost+(b (y.1 α)).cost) := by
    funext α
    rw [step]
    rfl
  unfold fee
  rw [eq,total_add]

-- 从上层路径分离所选截面的准确费用。末段的任何额外费用都会与截面本身的下界冲突。
theorem inlet_fee (pos : 0<n) (access : G.Inlet i a) (home : (rowGoal n).1 l=G.port i)
    (seal : Sealed (edge q) t) (metric : Metric t) (eq : compose f g=t)
    (last : Sound n (1,1) (edge q,3) g)
    (route : Route n (G.board (edge q,3) t) (G.board (1,1) f))
    (path : Walk (RealEdge n) (G.board (1,1) f) (fee (rowGoal n) (compose a f)) (rowGoal n)) :
    fee (rowGoal n) (compose a f)=score n (G.board (1,1) f)+2 := by
  let S := G.board (edge q,3) t
  let u := G.board (1,1) f
  have hit (α) : u.1 α=(compose a f ((rowGoal n).1 α)).pos := by
    simp only [u,LocalGate.board,compose,(access _).1]
  have cost_all : fee (rowGoal n) (compose a t)=score n S+2 :=
    LocalGate.full_cost access pos seal metric _ home
  rw [←eq,←compose_assoc,fee_add hit] at cost_all
  obtain ⟨v,_,blank,tiles,p⟩ := last (labels n) (clean_labels n) (complete_labels n) u route.2.1 rfl
  have same : v=S := by
    refine Prod.ext ?_ blank
    funext α
    simp only [tiles,S,u,LocalGate.board,←eq,compose]
  rw [same] at p
  have end_le : score n S≤score n u+fee u g :=
    md_walk (clean_labels n) (complete_labels n) (reverse_path p) (rowGoal n)
  have min := route.2.2.2.1.2 _ path
  change score n u+2≤_ at min
  change _=score n u+2
  omega

structure Legs (n : Nat) (u x y : Normal n) (first middle : Flow) (p q : XY) : Prop where
  left : Filled n x
  right : Filled n y
  atX : x.2=q
  atY : y.2=p
  before : ∀ α,y.1 α=(first ((rowGoal n).1 α)).pos
  after : ∀ α,x.1 α=(middle (y.1 α)).pos
  paths : ∃ j m d, Walk (RealEdge n) u j x ∧ Walk (RealEdge n) x m y ∧
    Walk (RealEdge n) y d (rowGoal n) ∧ j+m+d=score n u+2

theorem legs {p q' : XY} (pos : 0<n) (access : G.Inlet i (compose (compose a b) c))
    (home : (rowGoal n).1 l=G.port i) (seal : Sealed (edge q) t) (metric : Metric t)
    (eq : compose f g=t) (first : Sound n (n,n) p a) (middle : Sound n p q' b)
    (out : Sound n q' (edge q,1) c)
    (upper : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (route : Route n (G.board (edge q,3) t) (G.board (1,1) f)) :
    ∃ x y, Legs n (G.board (1,1) f) x y a b p q' := by
  let T := rowGoal n
  let u := G.board (1,1) f
  obtain ⟨y,hy,by0,my,py⟩ := first (labels n) (clean_labels n) (complete_labels n)
    T (goal_full pos) rfl
  obtain ⟨x,hx,bx,mx,px⟩ := middle (labels n) (clean_labels n) (complete_labels n)
    y hy by0
  obtain ⟨w,_,bw,mw,pw⟩ := (out.join upper) (labels n) (clean_labels n) (complete_labels n)
    x hx bx
  have ux (α) : x.1 α=(compose a b (T.1 α)).pos := by rw [mx,my];rfl
  have same : w=u := by
    refine Prod.ext ?_ bw
    funext α
    change w.1 α=(f (G.send (T.1 α))).pos
    rw [mw,ux,← (access _).1]
    rfl
  rw [same] at pw
  have costs : fee T (compose (compose (compose a b) c) f)=
      fee T a+fee y b+fee x (compose c f) := by
    rw [compose_assoc (compose a b),fee_add ux,fee_add my]
  have path : Walk (RealEdge n) u (fee T (compose (compose (compose a b) c) f)) T := by
    rw [costs]
    exact reverse_path ((py.join px).join pw)
  have bill := inlet_fee pos access home seal metric eq last route path
  rw [costs] at bill
  refine ⟨x,y,hx,hy,bx,by0,my,mx,fee x (compose c f),fee y b,fee T a,reverse_path pw,
    reverse_path px,reverse_path py,?_⟩
  omega

#print axioms inlet_fee
#print axioms legs

-- MARKER
end Geo.Axis
