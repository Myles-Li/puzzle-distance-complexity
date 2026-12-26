-- SPDX-License-Identifier: MIT
-- 隐藏牌也按轴收费时，切去一个局部的四步折返，换为两步水平直达。
-- 下文先在任意真实滑块盘上给出可使用该替换的充分条件。
import PayerDynamic
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Axis
variable {n a b k : Nat} {u x y : Normal n} {P : List (Number n)}
  {z : XY} {l : Number n} {A : XY → Prop}

def Omitted (n : Nat) (P : List (Number n)) (A : XY → Prop) :=
  ∀ i∈P, ¬A ((rowGoal n).1 i)

def horizontal (p q : XY) := Adj p q ∧ p.1=q.1

-- 反向走法从状态 x 到 y。两格之间有一条平直的两个横步的候选捷径。
structure Shortcut (n : Nat) (x y : Normal n) (z : XY) (A : XY → Prop) : Prop where
  left : Filled n x
  right : Filled n y
  fit : InBoard n z
  enter : horizontal x.2 z
  leave : horizontal z y.2
  same : ∀ i, ¬A ((rowGoal n).1 i) → x.1 i=y.1 i ∧ x.1 i≠z
  moved : ∀ d, ∃ i j, i≠j ∧ A ((rowGoal n).1 i) ∧ A ((rowGoal n).1 j) ∧
    0<axis d x y i ∧ 0<axis d x y j

-- 在 y 处有一块最后回到原位的数字已经竖直走离，因而多出的两步只能由它竖直承担。
def Vault (n : Nat) (u : Normal n) (A : XY → Prop) :=
  ∃ (x y : Normal n) (z : XY) (l : Number n) (a b c : Nat),
    Shortcut n x y z A ∧ A ((rowGoal n).1 l) ∧ u.1 l=(rowGoal n).1 l ∧
    (y.1 l).1≠((rowGoal n).1 l).1 ∧ Walk (RealEdge n) u a x ∧
    Walk (RealEdge n) x b y ∧ Walk (RealEdge n) y c (rowGoal n) ∧ a+b+c=score n u+2

def skip : Tag (Number n) := (none,false)

theorem blind_move {p q : Box (Parking.Sub P)}
    (ok : Proper n p.1 p.2) (valid : InBoard n q.2)
    (near : horizontal p.2 q.2) (stay : p.1=q.1) (clear : ∀ i,p.1 i≠q.2) :
    rule n P p skip q := by
  refine ⟨ok,valid,near.1,?_,?_,.inl rfl,?_⟩
  · funext i
    simp [←stay,scatter,clear]
  · simp [skip,vertical,near.2]
  intro i
  simp [clear,skip]

theorem Shortcut.pass (s : Shortcut n x y z A) (miss : Omitted n P A) :
    Charged (rule n P) (project P x) [skip,skip] (project P y) := by
  let mid : Box (Parking.Sub P) := ((project P x).1,z)
  have pre : Proper n (project P x).1 (project P x).2 := Parking.restrict s.left.1 P
  have toY : Proper n (project P y).1 (project P y).2 := Parking.restrict s.right.1 P
  have eq : (project P x).1=(project P y).1 := by
    funext i
    exact (s.same i.val (miss i.val i.property)).1
  have off (i : Parking.Sub P) : (project P x).1 i≠z :=
    (s.same i.val (miss i.val i.property)).2
  have start : rule n P (project P x) skip mid := blind_move pre s.fit s.enter rfl off
  have ok : Proper n mid.1 mid.2 := ⟨s.fit,pre.labeled,off,pre.unique⟩
  have next : rule n P mid skip (project P y) :=
    blind_move ok toY.blank s.leave eq (fun i => by change (project P x).1 i≠_;rw [eq];exact toY.apart i)
  exact .snoc (.snoc .root start) next

theorem merged {U V : Type} [DecidableEq U] [DecidableEq V]
    {i j : U} {f : U → V} {l : List U} {v : V} (ne : i≠j)
    (left : f i=v) (right : f j=v) :
    count i l+count j l≤count v (l.map f) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    rw [List.map_cons,count,count,count]
    by_cases first : i=a
    · subst a
      rw [if_pos rfl,if_neg (Ne.symm ne),if_pos left.symm]
      omega
    rw [if_neg first]
    by_cases second : j=a
    · subst a
      rw [if_pos rfl,if_pos right.symm]
      omega
    rw [if_neg second]
    omega

theorem Shortcut.bill (s : Shortcut n x y z A) (miss : Omitted n P A)
    {w : List (Full (Number n))} (act : Common project (rule n) x y w) (d : Bool) :
    2≤count (none,d) (w.map (forget P)) := by
  obtain ⟨i,j,ne,ai,aj,mi,mj⟩ := s.moved d
  have li := cover_manhattan (common_covers act 1) (by decide) d i
  have lj := cover_manhattan (common_covers act 1) (by decide) d j
  have hi : i∉P := fun m => miss i m ai
  have hj : j∉P := fun m => miss j m aj
  have h : (i,d)≠(j,d) := by simp [ne]
  exact Nat.le_trans (by omega) (merged h (by simp [forget,hi]) (by simp [forget,hj]))

theorem vertical_extra {v w : List (Full (Number n))} (home : u.1 l=(rowGoal n).1 l)
    (gone : (y.1 l).1≠((rowGoal n).1 l).1)
    (a : Common project (rule n) u y v) (b : Common project (rule n) y (rowGoal n) w) :
    2≤count (l,true) (v++w) := by
  have left := wallet_lower a l true
  have right := wallet_lower b l true
  rw [count_add]
  simp [wallet_entry,axis,mdV,home] at left right
  omega

theorem reduced {left mid right w : List (Tag (Number n))}
    (full : ∀ a, count a (left++mid++right)=count a ((none,true)::(none,true)::w))
    (hi : ∀ d, 2≤count (none,d) mid) (a : Tag (Number n)) :
    count a (left++[skip,skip]++right)≤count a w := by
  have ro := full a
  simp only [count_add,count,skip] at ro ⊢
  by_cases v : a=(none,true)
  · subst a
    have := hi true
    simp at ro ⊢
    omega
  rw [if_neg v] at ro
  by_cases h : a=(none,false)
  · subst a
    have := hi false
    simp at ro ⊢
    omega
  rw [if_neg h]
  omega

theorem Vault.pay (s : Vault n u A) (miss : Omitted n P A) :
    ∃ w,Charged (rule n P) (project P u) w (project P (rowGoal n)) ∧
      Fits P (wallet n u (rowGoal n)) w := by
  obtain ⟨x,y,z,l,a,b,c,cut,inside,home,gone,p,q,r,len⟩ := s
  obtain ⟨v,lv,av⟩ := path_wallet (simulate n) p
  obtain ⟨w,lw,aw⟩ := path_wallet (simulate n) q
  obtain ⟨t,lt',at'⟩ := path_wallet (simulate n) r
  have len' : (v++w++t).length=score n u+2 := by
    rw [List.length_append,List.length_append,lv,lw,lt',len]
  have pay := one_axis home true (vertical_extra home gone (combine av aw) at')
    (combine (combine av aw) at') len'
  have full := forgotten pay (forget P)
  have off : l∉P := fun m => miss l m inside
  simp only [List.map_append,List.map_cons,show forget P (l,true)=(none,true) by simp [forget,off]] at full
  exact ⟨_,((av P).join (cut.pass miss)).join (at' P),reduced full (cut.bill miss aw)⟩

#print axioms Shortcut.pass
#print axioms Shortcut.bill
#print axioms vertical_extra
#print axioms reduced
#print axioms Vault.pay

-- MARKER
end Geo.Axis
