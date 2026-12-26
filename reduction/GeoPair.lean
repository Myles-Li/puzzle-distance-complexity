-- SPDX-License-Identifier: MIT
import GeoHop
import GeoPlain

/-! 连续两圈相同列上的全部绕道。从实际滑动得到总费用和内外两套精确输出。 -/
namespace Geo
open Classical ClearRows
variable {n : Nat} {X Y Q u w c : Int} {P : Int → Prop}

theorem sound_hop (hx : 1≤X) (hy : 1≤Y) (xm : X≤n) (ym : Y≤n)
    (hu : 1≤u) (uw : u+1≤n) (P : Int → Prop) :
    Sound n (X,u) (X,u+1) (nextHop X Y u P) := by
  unfold nextHop
  split
  · unfold cornerHop
    apply Sound.join (b:=(Y,u))
    · apply sound_line <;> simp [InBoard] <;> omega
    apply Sound.join (b:=(Y,u+1))
    all_goals apply sound_line <;> simp [InBoard] <;> omega
  apply sound_line <;> simp [InBoard] <;> omega

theorem sound_sweep (hx : 1≤X) (hy : 1≤Y) (xm : X≤n) (ym : Y≤n)
    (xy : X+1=Y ∨ Y+1=X) (hu : 1≤u) (hw : w≤n) (uw : u≤w) (g : Gaps P) :
    Sound n (X,u) (X,w) (sweep X Y u w P) := by
  suffices aux : ∀ j : Nat, w-u=(j:Int) → Sound n (X,u) (X,w) (sweep X Y u w P) by
    apply aux (w-u).toNat
    exact (Int.toNat_of_nonneg (by omega : 0≤w-u)).symm
  intro j
  induction j generalizing u with
  | zero =>
    intro h
    have eq : u=w := by omega
    subst u
    rw [empty_sweep]
    apply sound_unit
  | succ j ih =>
    intro h
    rw [split_sweep xy g (by omega : u<w)]
    apply Sound.join (b:=(X,u+1))
    · apply sound_hop <;> omega
    apply ih <;> omega

noncomputable def detourLap (X Y Q u w : Int) (P : Int → Prop) :=
  compose (sweep X Y u w P) (tailLap X Q u w)

noncomputable def pair (X Y Q u w : Int) (P : Int → Prop) :=
  compose (detourLap X Y Q u w P) (detourLap X Y Q (u+1) (w-1) P)

theorem sound_detour (hx : 1≤X) (hy : 1≤Y) (hq : Q≤n) (xq : X<Q) (yq : Y<Q)
    (xy : X+1=Y ∨ Y+1=X) (hu : 1≤u) (hw : w≤n) (uw : u+1≤w) (g : Gaps P) :
    Sound n (X,u) (X,u+1) (detourLap X Y Q u w P) := by
  apply Sound.join (b:=(X,w))
  · apply sound_sweep <;> first | assumption | omega
  apply sound_tailLap <;> assumption

theorem sound_pair (hx : 1≤X) (hy : 1≤Y) (hq : Q≤n) (xq : X<Q) (yq : Y<Q)
    (xy : X+1=Y ∨ Y+1=X) (hu : 1≤u) (hw : w≤n) (uw : u+3≤w)
    (g : Gaps P) (_r : range u w P) :
    Sound n (X,u) (X,u+2) (pair X Y Q u w P) := by
  rw [show u+2=u+1+1 by omega]
  apply Sound.join (b:=(X,u+1))
  all_goals apply sound_detour <;> first | assumption | omega



theorem detour_X (xq : X<Q) (yq : Y<Q) (P : Int → Prop) (lo : u+2<c) (hi : c<w) :
    detourLap X Y Q u w P (X,c) =
      if P (c-1) then ⟨(Y,c),1⟩ else ⟨(X,c-1),1⟩ := by
  have e := sweep_X (X:=X) Y P (by omega : u<c) (by omega : c≤w)
  rw [detourLap,comp_stop,e]
  apply tailLap_mid xq <;> rw [e] <;> split <;> simp only <;> omega

theorem detour_Y (xq : X<Q) (yq : Y<Q) (xy : X≠Y) (P : Int → Prop)
    (lo : u+2<c) (hi : c<w) :
    detourLap X Y Q u w P (Y,c) =
      if P c then ⟨(X,c),1⟩ else if P (c-1) then ⟨(Y,c-1),1⟩ else ⟨(Y,c),0⟩ := by
  have e := sweep_Y (P:=P) xy (by omega : u<c) hi
  rw [detourLap,comp_stop,e]
  apply tailLap_mid xq <;> rw [e] <;> repeat' first | omega | split | simp only

theorem detour_else (xq : X<Q) (P : Int → Prop) (v : XY)
    (x : v.1≠X) (y : v.1≠Y) (h : v.1<Q) (lo : u+1<v.2) (hi : v.2<w) :
    detourLap X Y Q u w P v=⟨v,0⟩ := by
  rw [detourLap,comp_static (sweep_else u w P x y)]
  exact tailLap_mid xq h lo hi

theorem pair_X (xq : X<Q) (yq : Y<Q) (xy : X≠Y) (g : Gaps P)
    (lo : u+6<c) (hi : c+6<w) :
    pair X Y Q u w P (X,c)=exchange X Y P (X,c) := by
  have a := detour_X xq yq P (by omega : u+2<c) (by omega : c<w)
  by_cases h : P (c-1)
  · rw [if_pos h] at a
    have b := detour_Y xq yq xy P (by omega : u+1+2<c) (by omega : c<w-1)
    have n : ¬ P c := by simpa using (separated g h).2
    rw [if_neg n,if_pos h] at b
    rw [pair,comp_eq a b]
    simp [exchange,h]
  rw [if_neg h] at a
  have b := detour_X xq yq P (by omega : u+1+2<c-1) (by omega : c-1<w-1)
  rw [show c-1-1=c-2 by omega] at b
  by_cases t : P (c-2)
  · rw [if_pos t] at b
    rw [pair,comp_eq a b]
    simp [exchange,t]
  rw [if_neg t] at b
  rw [pair,comp_eq a b]
  simp [exchange,h,t]


theorem pair_Y (xq : X<Q) (yq : Y<Q) (xy : X≠Y) (g : Gaps P)
    (lo : u+6<c) (hi : c+6<w) :
    pair X Y Q u w P (Y,c)=exchange X Y P (Y,c) := by
  have a := detour_Y xq yq xy P (by omega : u+2<c) (by omega : c<w)
  by_cases h : P c
  · rw [if_pos h] at a
    have b := detour_X xq yq P (by omega : u+1+2<c) (by omega : c<w-1)
    rw [if_neg (separated g h).1] at b
    rw [pair,comp_eq a b]
    simp [exchange,h,Ne.symm xy]
  rw [if_neg h] at a
  by_cases t : P (c-1)
  · rw [if_pos t] at a
    have b := detour_Y xq yq xy P (by omega : u+1+2<c-1) (by omega : c-1<w-1)
    rw [if_pos t] at b
    rw [pair,comp_eq a b]
    simp [exchange,t,Ne.symm xy]
  rw [if_neg t] at a
  have b := detour_Y xq yq xy P (by omega : u+1+2<c) (by omega : c<w-1)
  rw [if_neg h,if_neg t] at b
  rw [pair,comp_static a,b]
  simp [exchange,h,t,Ne.symm xy]

theorem pair_mid (xq : X<Q) (yq : Y<Q) (xy : X≠Y) (g : Gaps P)
    (v : XY) (h : v.1<Q) (lo : u+6<v.2) (hi : v.2+6<w) :
    pair X Y Q u w P v=exchange X Y P v := by
  rcases v with ⟨r,c⟩
  by_cases x : r=X
  · subst r
    exact pair_X xq yq xy g lo hi
  by_cases y : r=Y
  · subst r
    exact pair_Y xq yq xy g lo hi
  have s := detour_else xq P (Y:=Y) (r,c) x y h (by omega : u+1<c) (by omega : c<w)
  have t := detour_else xq P (Y:=Y) (r,c) x y h (by omega : u+1+1<c) (by omega : c<w-1)
  rw [pair,comp_static s,t]
  simp [exchange,x,y]


/- 先反推第二圈可能遇到绕道的牌。返程段从外部绝不会把牌送进这种位置。 -/
def NearSlot (X Y : Int) (P : Int → Prop) (v : XY) :=
  (v.1=X ∨ v.1=Y) ∧ (P v.2 ∨ P (v.2-1))

def Risk (X Y : Int) (P : Int → Prop) (v : XY) :=
  (v.1=X ∨ v.1=Y) ∧ (P v.2 ∨ P (v.2-1) ∨ P (v.2-2))

theorem detour_clear (uw : u≤w) {v : XY} (off : ¬NearSlot X Y P v) :
    detourLap X Y Q u w P v=plainLap X Q u w v := by
  have first : sweep X Y u w P v=line (X,u) (X,w) v := by
    rw [line_right uw]
    by_cases x : v.1=X
    · have h : ¬P (v.2-1) := fun t => off ⟨Or.inl x,Or.inr t⟩
      have k : ¬P v.2 := fun t => off ⟨Or.inl x,Or.inl t⟩
      simp [sweep,x,h,k,hot]
    by_cases y : v.1=Y
    · have h : ¬P (v.2-1) := fun t => off ⟨Or.inr y,Or.inr t⟩
      have k : ¬P v.2 := fun t => off ⟨Or.inr y,Or.inl t⟩
      simp [sweep,x,h,k,hot]
    simp [sweep,x,y]
  simp only [detourLap,plainLap,compose,first]

theorem second_near (xq : X<Q) (yq : Y<Q) (uw : u≤w) (r : range u w P)
    {v : XY} (touch : NearSlot X Y P (plainLap X Q u w v).pos) :
    Risk X Y P v := by
  let t := line (X,u) (X,w) v
  let z := (tailLap X Q u w t.pos).pos
  change NearSlot X Y P z at touch
  obtain ⟨rows,cols⟩ := touch
  have inner : u+1<z.2 ∧ z.2<w := by
    rcases cols with l|l <;> have := r _ l <;> omega
  have fix := tailLap_inv (v:=t.pos) xq (by change z.1<Q; omega) inner.1 inner.2
  have saved : z=t.pos := by have e := congrArg Token.pos fix; exact e
  rw [saved] at rows cols
  dsimp only [t] at rows cols
  rw [line_right uw] at rows cols
  split at rows
  · rename_i yes
    rw [if_pos yes] at cols
    change P (v.2-1) ∨ P (v.2-1-1) at cols
    rw [show v.2-1-1=v.2-2 by omega] at cols
    exact ⟨rows,Or.inr cols⟩
  rename_i no
  rw [if_neg no] at cols
  exact ⟨rows,cols.imp_right Or.inl⟩

theorem pair_clear (xq : X<Q) (yq : Y<Q) (uw : u+3≤w) (r : range u w P)
    (v : XY) (safe : ¬Risk X Y P v) : pair X Y Q u w P v=plainPair X Q u w v := by
  have first : ¬NearSlot X Y P v := fun t => safe ⟨t.1,t.2.imp_right Or.inl⟩
  have second : ¬NearSlot X Y P (plainLap X Q u w v).pos :=
    fun t => safe (second_near xq yq (by omega) r t)
  have f := detour_clear (Q:=Q) (by omega : u≤w) first
  have g := detour_clear (Q:=Q) (by omega : u+1≤w-1) second
  simp only [pair,plainPair,compose,f,g]


theorem pair_far (xq : X<Q) (yq : Y<Q) (uw : u+3≤w) (r : range u w P)
    (v : XY) (far : ∀ c, P c → v.2<c-4 ∨ c+4<v.2) :
    pair X Y Q u w P v=plainPair X Q u w v := by
  apply pair_clear xq yq uw r v
  rintro ⟨_,a|b|c⟩
  · have := far _ a
    omega
  · have := far _ b
    omega
  have := far _ c
  omega

theorem pair_other (xq : X<Q) (yq : Y<Q) (uw : u+3≤w) (r : range u w P)
    (v : XY) (vx : v.1≠X) (vy : v.1≠Y) :
    pair X Y Q u w P v=plainPair X Q u w v :=
  pair_clear xq yq uw r v (fun t => t.1.elim vx vy)

#print axioms sound_pair
#print axioms pair_mid
#print axioms pair_far
#print axioms pair_other

end Geo
