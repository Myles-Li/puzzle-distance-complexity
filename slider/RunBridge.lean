-- SPDX-License-Identifier: MIT
import BoardWalk
import SlideCore

/-!
把有限盘的实际空格行走和自然数坐标上的预算语义严格对齐。
外部坐标都延拓为原位，交换只在盘内发生。预算语义允许提前停止。
-/
namespace Physical.Sync
variable {n k : Nat} {β p q : Pos n} {A B : Board n} {qs : List (Pos n)}

def point (p : Pos n) : SlideCore.Cell := (p.1.val,p.2.val)

def toPos (x : SlideCore.Cell) (h : SlideCore.inside n x) : Pos n :=
  (⟨x.1,h.1⟩,⟨x.2,h.2⟩)

def extend (A : Board n) (x : SlideCore.Cell) :=
  if h : x.1 < n ∧ x.2 < n then point (A (toPos x h)) else x

theorem inside (p : Pos n) : SlideCore.inside n (point p) := ⟨p.1.isLt,p.2.isLt⟩

theorem inside_pos (x : SlideCore.Cell) (h : SlideCore.inside n x) : point (toPos x h) = x := rfl

theorem inject (h : point p = point q) : p = q :=
  Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem here (A : Board n) (p : Pos n) : extend A (point p) = point (A p) := by
  have h := inside p
  unfold SlideCore.inside at h
  rw [extend,dif_pos h]
  rfl

theorem extend_inj (h : extend A = extend B) : A = B := by
  funext i
  apply inject
  rw [← here,← here,h]

theorem extend_id (n : Nat) : extend (n:=n) id = id := by
  funext x
  rw [extend]
  split <;> rfl

theorem adjacent (p q : Pos n) :
    TileCharge.Adj (emb p) (emb q) ↔ SlideCore.dist (point p) (point q) = 1 := by
  simp only [TileCharge.Adj,emb,SlideCore.dist,point]
  omega


theorem swap (A : Board n) (p q : Pos n) :
    extend (trade A p q) = SlideCore.swap (point p) (point q) (extend A) := by
  funext x
  by_cases hx : SlideCore.inside n x
  · obtain ⟨i,rfl⟩ : ∃ i : Pos n, point i = x := ⟨toPos x hx,rfl⟩
    rw [here,SlideCore.swap,SlideCore.exchange,trade]
    by_cases ip : i = p
    · rw [if_pos ip,if_pos (congrArg point ip),here]
    rw [if_neg ip,if_neg (fun h => ip (inject h))]
    by_cases iq : i = q
    · rw [if_pos iq,if_pos (congrArg point iq),here]
    rw [if_neg iq,if_neg (fun h => iq (inject h)),here]
  have xp : x ≠ point p := fun e => hx (e.symm ▸ inside p)
  have xq : x ≠ point q := fun e => hx (e.symm ▸ inside q)
  unfold SlideCore.inside at hx
  rw [SlideCore.swap,SlideCore.exchange,if_neg xp,if_neg xq,
    extend,extend,dif_neg hx,dif_neg hx]

theorem run (h : Walk β A p qs B q) :
    SlideCore.Run n (extend A) (extend B) (point p) (point q) qs.length := by
  induction h with
  | stop => exact .stop (inside _)
  | step _ step _ ih =>
    rw [swap] at ih
    exact .step (inside _) (inside _) ((adjacent _ _).mp step) ih

#print axioms run


theorem recover_aux {U V : SlideCore.Board} {x y : SlideCore.Cell}
    (h : SlideCore.Run n U V x y k) (init : extend A = U) (fin : extend B = V)
    (start : point p = x) (last : point q = y) (hole : A p = β) :
    ∃ qs, Walk β A p qs B q ∧ qs.length ≤ k := by
  induction h generalizing A p with
  | stop =>
    have e := extend_inj (init.trans fin.symm)
    have l := inject (start.trans last.symm)
    subst A p
    exact ⟨[],.stop hole,Nat.zero_le _⟩
  | @step U V x u y k _ hu adj _ ih =>
    let t : Pos n := toPos u hu
    have at_t : point t = u := rfl
    have e : TileCharge.Adj (emb p) (emb t) :=
      (adjacent _ _).mpr (by rw [start,at_t]; exact adj)
    have blank : trade A p t t = β := by simp [trade,apart e,hole]
    have eq : extend (trade A p t) = SlideCore.swap x u U := by rw [swap,start,at_t,init]
    obtain ⟨qs,path,len⟩ := ih eq fin at_t last blank
    exact ⟨t::qs,.step hole e path,Nat.succ_le_succ len⟩

theorem recover (h : SlideCore.Run n (extend A) (extend B) (point p) (point q) k)
    (hole : A p = β) : ∃ qs, Walk β A p qs B q ∧ qs.length ≤ k :=
  recover_aux h rfl rfl rfl rfl hole

#print axioms recover

end Physical.Sync
