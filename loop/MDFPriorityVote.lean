-- SPDX-License-Identifier: MIT
-- 一次从右向左的扫描，同时判断第二项出现以及第一项是否曾先于第二项。
import MDFPrioritySeed
namespace MDBudget.Priority
open MDFlow MDFlow.Bip.Source
open MDFlow.Priority (Selector origin ahead elect which)
variable {A I J : Type} [DecidableEq A] [DecidableEq I] [DecidableEq J]

def compare (x y : A) : List A → Bill (Bool × Bool)
  | [] => .one (false,false)
  | i::xs =>
    let r := compare x y xs
    ⟨(decide (y=i)||r.val.1,(decide (i=x)&&r.val.1)||r.val.2),r.time+1⟩

theorem compare_ok (x y : A) (xs : List A) :
    (compare x y xs).val.1=decide (y∈xs) ∧
    (compare x y xs).val.2=ahead x y xs ∧ (compare x y xs).time=xs.length+1 := by
  induction xs with
  | nil => simp [compare,Bill.one,ahead]
  | cons i xs ih => simp [compare,ahead,ih.1,ih.2.1,ih.2.2]

def vote (xs : List (Old I J)) (s : Selector (Test I J)) (a : Bool) : Bill Bool :=
  let x := origin a s false
  let y := origin a s true
  let t := if MDFlow.Triple.polarity s.1 then compare y x xs else compare x y xs
  ⟨!t.val.2,t.time+1⟩

theorem vote_ok (F : MDFlow.Triple I J) (x : Option (I → Bool))
    (s : Selector (Test I J)) (a : Bool) :
    (vote (initial F x) s a).val=elect F.schema (truth x) s a ∧
    (vote (initial F x) s a).time=Source.width F.net+1 := by
  have t := MDFlow.Priority.width F.schema (MDFlow.Priority.core (truth x))
  have h : F.schema.neg s.1=MDFlow.Triple.polarity s.1 := rfl
  dsimp only [vote,initial,elect]
  rw [h]
  split
  · rw [(compare_ok _ _ _).2.1,(compare_ok _ _ _).2.2,t,
      MDFlow.Priority.ahead_origin _ _ _ _ (by decide : true≠false)]
    exact ⟨rfl,rfl⟩
  · rw [(compare_ok _ _ _).2.1,(compare_ok _ _ _).2.2,t,
      MDFlow.Priority.ahead_origin _ _ _ _ (by decide : false≠true)]
    exact ⟨rfl,rfl⟩

def modes (a : Witness I) (xs : List (Old I J)) : Control I J → Bill Bool
  | .inl p => signed a p
  | .inr (c,false) => vote xs (c,false) false
  | .inr (c,true) => (vote xs (c,false) false).bind (vote xs (c,true))

def modeCost (d w : Nat) := d+2*w+3

theorem modes_ok (F : MDFlow.Triple I J) (x : Option (I → Bool)) (t : Control I J) :
    (modes (labels F x) (initial F x) t).val=MDFlow.Priority.assigned F.schema (truth x) t ∧
    (modes (labels F x) (initial F x) t).time≤modeCost (n F) (Source.width F.net) := by
  rcases t with p|⟨c,b⟩
  · obtain ⟨u,v⟩ := signed_ok F x p
    dsimp only [modes,modeCost]
    exact ⟨u,by omega⟩
  · cases b <;> dsimp only [modes,Bill.bind,modeCost] <;>
      simp only [(vote_ok _ _ _ _).1,(vote_ok _ _ _ _).2] <;>
      exact ⟨rfl,by omega⟩

#print axioms modes_ok
end MDBudget.Priority
