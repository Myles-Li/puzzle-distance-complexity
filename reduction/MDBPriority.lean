-- SPDX-License-Identifier: MIT
import MDBGap
import MDFPriorityLaw
/-!
优先次序固定后的三槽编译。盘面尺寸只依赖变量、子句数，允许孤立变量和重复文字。
每个严格模式给一条方向串，所有真实曼哈顿长度的解都能恢复源赋值。
-/
namespace MDBudget.PriorityBoard
open MDFlow.Bip (Card)
open MDFlow.Bip.Source (n m satCount sat_card Satisfies)
open MDFlow.Parsimonious MDFlow.Boolean
open MDGrid (expand_area four_mul predicted_bounds)
open MDJoin MDCalls Parking Belt.Reversed OptimalSearch MDBudget.Match
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4000
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : MDFlow.Triple I J)

def box := MDFlow.Priority.net F.schema
def size (d r : Nat) := 136*(16*d+7*r+1)+123

theorem fit : side (box F)=size (n F) (m F) := by
  rw [side,box,MDGrid.size,(MDFlow.Parsimonious.sizes F).1,(MDFlow.Parsimonious.sizes F).2,n,m,size]
  omega

theorem ratio_aux (a b h d r : Nat)
    (s : a=6*d+2*r+1) (t : b=5*(r+2*d))
    (l : 408*(a*a)+544*(a*b)+272*(b*b)+819*a+538*b+146≤h)
    (u : h≤735*(a*a)+1116*(a*b)+508*(b*b)+1030*a+724*b+180) :
    let k := 136*(a+b)+123
    32*h≤k*k ∧ k*k≤66*h := by
  dsimp only
  rw [expand_area]
  subst a
  rw [show b=10*d+5*r by omega] at l u ⊢
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    four_mul 6 6 d d,four_mul 6 2 d r,four_mul 2 6 r d,four_mul 2 2 r r,
    four_mul 6 10 d d,four_mul 6 5 d r,four_mul 2 10 r d,four_mul 2 5 r r,
    four_mul 10 10 d d,four_mul 10 5 d r,four_mul 5 10 r d,four_mul 5 5 r r] at l u ⊢
  rw [Nat.mul_comm r d] at l u ⊢
  have x := Nat.zero_le (d*d)
  have y := Nat.zero_le (d*r)
  have z := Nat.zero_le (r*r)
  constructor <;> omega

theorem area :
    let N := box F
    32*M N≤side N*side N ∧ side N*side N≤66*M N := by
  have t := predicted_bounds (box F)
  dsimp only [M,side,start]
  rw [printing_score,MDGrid.size]
  exact ratio_aux _ _ _ (n F) (m F) (MDFlow.Parsimonious.sizes F).1 (MDFlow.Parsimonious.sizes F).2 t.1 t.2

def spare := paid (box F) (safety F) (rescue F)
def emit (x : I → Bool) := write (box F) (encode F) (play F) x
def restore (ds : List Arrow.Dir) := decode F (modes (box F) ds)

theorem direct (x : I → Bool) (p : Satisfies F x) :
    strict (box F) (emit F x) ∧ restore F (emit F x)=x := by
  refine ⟨((law F).send p).1,?_⟩
  rw [restore,emit,box,(law F).exact_modes p]
  exact ((law F).forward x p).2.2

theorem inverse (ds : List Arrow.Dir) (h : strict (box F) ds) :
    Satisfies F (restore F ds) ∧ emit F (restore F ds)=ds :=
  (law F).inverse_fast h

theorem one_to_one :
    (∀ x,Satisfies F x → strict (box F) (emit F x) ∧ restore F (emit F x)=x) ∧
    (∀ ds,strict (box F) ds → Satisfies F (restore F ds) ∧ emit F (restore F ds)=ds) :=
  ⟨direct F,inverse F⟩

theorem total :
    let N := box F
    Card (strict N) (satCount F) ∧ Arrow.Manhattan (side N) (start N)=satCount F ∧
    Card (fun v => (Raster.guess (side N) (Output.entries (side N) (start N)) v).val=true)
      (satCount F) :=
  ⟨(law F).count (sat_card F),(law F).census (sat_card F),(law F).bit_count (sat_card F)⟩

theorem gap :
    let N := box F
    Arrow.Moves (side N) (start N) (spare F) (rowGoal (side N)) ∧
    (spare F).length=M N+2 ∧ (ground N ↔ F.Sat) ∧
    (shortest N (spare F) ↔ ¬F.Sat) ∧
    (Exact (RealEdge (side N)) (start N) (rowGoal (side N)) (M N+2) ↔ ¬F.Sat) := by
  obtain ⟨v,g⟩ := backup F
  obtain ⟨p,e⟩ := paid_ok v g
  exact ⟨p,e,(law F).low,(law F).high v g,(law F).exact v g⟩

end MDBudget.PriorityBoard
