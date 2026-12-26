-- SPDX-License-Identifier: MIT
-- 松弛允许同一行或同一列内，恰好一张未选牌与空格免费交换两次，其余全部为真实滑步。
import PayerOverlay
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
variable {n k a b c : Nat} {x y X Y u : Normal n} {α : Number n} {d : Bool}

def exchange (x : Normal n) (α : Number n) : Normal n :=
  ((fun i => if i=α then x.2 else x.1 i),x.1 α)

theorem exchange_full (fx : Filled n x) (α : Number n) : Filled n (exchange x α) := by
  refine ⟨⟨fx.1.labeled _,?_,?_,?_⟩,?_⟩
  · intro i
    simp only [exchange]
    split
    · exact fx.1.blank
    exact fx.1.labeled _
  · intro i
    simp only [exchange]
    split
    · exact Ne.symm (fx.1.apart α)
    next ne => exact fun e => ne (fx.1.unique _ _ e)
  · intro i j
    simp only [exchange]
    split <;> split
    · next a b => exact fun _ => a.trans b.symm
    · exact fun e => False.elim (fx.1.apart _ e.symm)
    · exact fun e => False.elim (fx.1.apart _ e)
    exact fx.1.unique _ _
  intro v valid ne
  by_cases hit : v=x.2
  · exact ⟨α,by simp [exchange,hit]⟩
  obtain ⟨i,eq⟩ := fx.2 _ valid hit
  have diff : i≠α := fun same => ne (by rw [←eq,same];rfl)
  exact ⟨i,by simp [exchange,diff,eq]⟩

theorem exchange_twice (x : Normal n) (α : Number n) : exchange (exchange x α) α=x := by
  refine Prod.ext ?_ (by simp [exchange])
  funext i
  by_cases e : i=α <;> simp [exchange,e]

-- 方向 d=true 遗忘同行中的列，false 遗忘同列中的行。
structure Pair (n : Nat) (d : Bool) (α : Number n) (x X Y y : Normal n) : Prop where
  outerLeft : Filled n x
  innerLeft : Filled n X
  innerRight : Filled n Y
  outerRight : Filled n y
  same : x.2=y.2 ∧ x.1 α=y.1 α
  line : mainAxis d x.2=mainAxis d (x.1 α)
  first : X=exchange x α
  last : Y=exchange y α

def Bypass (n : Nat) (d : Bool) (u : Normal n) (α : Number n) :=
  u.1 α=(rowGoal n).1 α ∧
    ∃ x X Y y a b c, Pair n d α x X Y y ∧ Walk (RealEdge n) u a x ∧
      Walk (RealEdge n) X b Y ∧ Walk (RealEdge n) y c (rowGoal n) ∧ a+b+c≤score n u

-- 投影试验允许原盘真实走法。另一个选择是只在一段真实走法前后各交换一次。
def Action (n : Nat) (x : Normal n) (a : Full (Number n)) (y : Normal n) :=
  RealEdge n x y ∧ x.1 a.1=y.2 ∧ a.2=vertical x.2 y.2

def Transcript (n : Nat) (u x : Normal n) (w : List (Full (Number n))) :=
  Charged (Action n) u w x ∧ Common project (rule n) u x w

theorem transcript (p : Walk (RealEdge n) u a x) :
    ∃ w,w.length=a ∧ Transcript n u x w := by
  induction p with
  | root => exact ⟨[],rfl,.root,fun _ => .root⟩
  | @snoc k x y _ e ih =>
    obtain ⟨w,len,real,tr⟩ := ih
    obtain ⟨a,proj⟩ := simulate n x y e
    let i : Parking.Sub [a.1] := ⟨a.1,by simp⟩
    have h := (proj [a.1]).2.2.2.2.2.2 i
    have hit : x.1 a.1=y.2 := h.mpr (by simp [i,forget])
    have move : Action n x a y := ⟨e,hit,(proj []).2.2.2.2.1⟩
    refine ⟨w++[a],by simp [len],.snoc real move,?_⟩
    intro P
    rw [List.map_append]
    exact .snoc (tr P) (proj P)

theorem Transcript.join {v w : List (Full (Number n))}
    (p : Transcript n u x v) (q : Transcript n x y w) : Transcript n u y (v++w) := by
  exact ⟨p.1.join q.1,combine p.2 q.2⟩

def Replay (n : Nat) (d : Bool) (P : List (Number n)) (u : Normal n)
    (w : List (Full (Number n))) :=
  Transcript n u (rowGoal n) w ∨
    ∃ (α : Number n), ∃ x X Y y r s t,α∉P ∧ Pair n d α x X Y y ∧
      Transcript n u x r ∧ Transcript n X Y s ∧ Transcript n y (rowGoal n) t ∧ w=r++s++t

theorem Bypass.replay (h : Bypass n d u α) (P : List (Number n)) (miss : α∉P) :
    ∃ w, Replay n d P u w ∧ ∀ a,count a w=count a (wallet n u (rowGoal n)) := by
  obtain ⟨home,x,X,Y,y,a,b,c,z,p,q,r,low⟩ := h
  obtain ⟨l,ll,hl⟩ := transcript p
  obtain ⟨m,lm,hm⟩ := transcript q
  obtain ⟨s,ls,hs⟩ := transcript r
  have le : (l++m++s).length≤(wallet n u (rowGoal n)).length := by
    rw [List.length_append,List.length_append,ll,lm,ls,wallet_size]
    exact low
  have cnt (i) : count i (wallet n u (rowGoal n))≤count i (l++m++s) := by
    obtain ⟨j,v⟩ := i
    rw [wallet_entry,count_add,count_add]
    by_cases hit : j=α
    · subst j
      cases v <;> simp [axis,mdV,mdH,budgetH,home]
    have L := wallet_lower hl.2 j v
    have M := wallet_lower hm.2 j v
    have R := wallet_lower hs.2 j v
    rw [z.first,z.last] at M
    cases v <;> simp [wallet_entry,axis,mdV,mdH,budgetH,exchange,hit] at L M R ⊢ <;> omega
  have hi := cost_counts (fun _ => 1) _ _ cnt
  have ones (w : List (Full (Number n))) : OptimalSearch.cost (fun _ => 1) w=w.length := by
    induction w with
    | nil => rfl
    | cons _ _ ih => rw [cost_cons,List.length_cons,ih,Nat.add_comm]
  rw [ones,ones] at hi
  exact ⟨_,.inr ⟨α,x,X,Y,y,l,m,s,miss,z,hl,hm,hs,rfl⟩,saturated (Nat.le_antisymm hi le) cnt⟩

#print axioms exchange_full
#print axioms exchange_twice
#print axioms transcript
#print axioms Bypass.replay
-- MARKER
end Geo.Axis
