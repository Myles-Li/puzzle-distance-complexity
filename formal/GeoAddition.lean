-- SPDX-License-Identifier: MIT
import GeoMount
/-!
同一中间盘可由任一入口到达。证明额外的两步确实归在指定数字上。
-/
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo
open Nest
set_option maxHeartbeats 950000
variable {n q k : Nat} {G : LocalGate n q k} {f g b c t : Flow} {via stop : XY}
    {S u : Normal n}

def Slip (n : Nat) (u : Normal n) (l : Number n) :=
  u.1 l=(rowGoal n).1 l ∧ ∃ z a b,
    Walk (RealEdge n) u a z ∧ Walk (RealEdge n) z b (rowGoal n) ∧
    z.1 l≠(rowGoal n).1 l ∧ a+b=score n u+2

def Route (n : Nat) (S u : Normal n) :=
  Filled n S ∧ Filled n u ∧
  Exact (RealEdge n) S (rowGoal n) (score n S+2) ∧
  Exact (RealEdge n) u (rowGoal n) (score n u+2) ∧
  ∃ d, Walk (RealEdge n) S d u ∧ d+score n u=score n S

theorem LocalGate.connection (pos : 0<n)
    (first : Sound n (edge q,1) (1,1) f) (last : Sound n (1,1) (edge q,3) g)
    (above : Above (edge q) f) (seal : Sealed (edge q) t) (metric : Metric t)
    (eq : compose f g=t)
    {i : Fin k} {l : Number n} (lab : (rowGoal n).1 l=G.port i)
    (arrive : Sound n (n,n) via b) (leave : Sound n via (edge q,1) c)
    (gone : (b (G.port i)).pos≠G.port i) (access : G.Inlet i (compose b c)) :
    Route n (G.board (edge q,3) t) (G.board (1,1) f) ∧ Slip n (G.board (1,1) f) l := by
  let T := rowGoal n
  let S := G.board (edge q,3) t
  let u := G.board (1,1) f
  have okS : G.Frozen t := fun v hv => seal.1 _ (.inl (G.valid v hv).2.2)
  have okM : G.Frozen f := fun v hv => above v (Int.le_of_lt (G.valid v hv).2.2)
  have lo : ∀ h, Walk (RealEdge n) S h T → score n S+2≤h :=
    fun _ => local_penalty pos G.no_blank (LocalGate.wall okS _) (LocalGate.locked pos okS _)
  have mid : ∀ h, Walk (RealEdge n) u h T → score n u+2≤h :=
    fun _ => local_penalty pos G.no_blank (LocalGate.wall okM _) (LocalGate.locked pos okM _)
  obtain ⟨z,hz,bz,mz,p⟩ := arrive (labels n) (clean_labels n) (complete_labels n)
    T (goal_full pos) rfl
  obtain ⟨v,hv,bv,mv,r⟩ := (leave.join first) (labels n) (clean_labels n)
    (complete_labels n) z hz bz
  obtain ⟨w,hw,bw,mw,s⟩ := last (labels n) (clean_labels n) (complete_labels n) v hv bv
  have ev : v=u := by
    refine Prod.ext ?_ bv
    funext j
    change v.1 j=(f (G.send (T.1 j))).pos
    rw [mv,mz,←(access _).1]; rfl
  have ew : w=S := by
    refine Prod.ext ?_ bw
    funext j
    change w.1 j=(t (G.send (T.1 j))).pos
    rw [mw,ev,←eq]; rfl
  let x := fun j => (b (T.1 j)).cost
  let y := fun j => (compose c f (z.1 j)).cost
  let d := fun j => (g (v.1 j)).cost
  let len := fun m => total ((labels n).map m)
  have rate : (fun j => (compose (compose b c) t (T.1 j)).cost) =
      (fun j => (x j+y j)+d j) := by
    funext j
    rw [←eq]
    simp only [x,y,d,mv,mz,compose,Nat.add_assoc]
  have bill : len x+len y+len d=score n S+2 := by
    have r := LocalGate.full_cost access pos seal metric (edge q,3) lab
    change total ((labels n).map (fun j => (compose (compose b c) t (T.1 j)).cost))=_ at r
    rw [rate,total_add,total_add] at r
    exact r
  have p' : Walk (RealEdge n) z (len x) T := reverse_path p
  have r' : Walk (RealEdge n) u (len y) z := ev ▸ reverse_path r
  have s' : Walk (RealEdge n) S (len d) u := by
    rw [←ev,←ew]; exact reverse_path s
  have whole := r'.join p'
  have lower := mid _ whole
  have early : score n S≤score n u+len d :=
    md_walk (clean_labels n) (complete_labels n) s' T
  have rest : len y+len x=score n u+2 := by omega
  have all : Walk (RealEdge n) S (score n S+2) T := by
    rw [show score n S+2=len d+(len y+len x) by omega]
    exact s'.join whole
  have hit : z.1 l≠(rowGoal n).1 l := by
    rw [mz,lab];exact gone
  rw [ev] at hv
  rw [ew] at hw
  rw [rest] at whole
  exact ⟨⟨hw,hv,⟨all,lo⟩,⟨whole,mid⟩,_,s',by change len d+score n u=score n S; omega⟩,
    LocalGate.rest G okM _ lab,z,_,_,r',p',hit,rest⟩

#print axioms LocalGate.connection
end Geo
