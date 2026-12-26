/-
SPDX-License-Identifier: MIT
在任意小方格的另三个角留下一个三循环。离开和返回小方格时只走左上方向的矩形。
标记往返代价与位置有关，净曼哈顿和的增加至多为四。
-/
import BasinAccess
open ClearRows Parking OptimalSearch Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
variable {n : Nat} {x y : Normal n} {a b z : XY}

theorem swap_growth (ok : Filled n x) (ha : InBoard n a) (hb : InBoard n b)
    (sa : a≠x.2) (sb : b≠x.2) (ab : a≠b) :
    score n (image (swap a b) x)≤score n x+2*md a b := by
  obtain ⟨i,hi⟩ := ok.2 a ha sa
  obtain ⟨j,hj⟩ := ok.2 b hb sb
  have ne : i≠j := by intro e; subst j; exact ab (hi.symm.trans hj)
  let f := weight (rowGoal n) x
  let g := weight (rowGoal n) (image (swap a b) x)
  have rest (t) (ti : t≠i) (tj : t≠j) : f t=g t := by
    have ta : x.1 t≠a := fun e => ti (ok.1.unique _ _ (e.trans hi.symm))
    have tb : x.1 t≠b := fun e => tj (ok.1.unique _ _ (e.trans hj.symm))
    simp [f,g,weight,image,swap,ta,tb]
  have account := transfer_pair f g ne rest
  have ia : g i≤f i+md a b := by
    simp only [f,g,weight,image,hi,swap,if_true]
    exact md_triangle _ _ _
  have jb : g j≤f j+md a b := by
    simp only [f,g,weight,image,hj,swap,Ne.symm ab,if_false,if_true]
    rw [md_symm a b]
    exact md_triangle _ _ _
  change total ((labels n).map g)≤total ((labels n).map f)+2*md a b
  omega

namespace Mark

def east (v : XY) : XY := (v.1,v.2+1)
def far (v : XY) : XY := (v.1+1,v.2+1)
def south (v : XY) : XY := (v.1+1,v.2)
def turn (v : XY) (p : XY) := swap (far v) (south v) (swap (east v) (far v) p)

theorem inject (v : XY) (p q : XY) (e : turn v p=turn v q) : p=q :=
  swap_inj.mp (swap_inj.mp e)

theorem away {v p : XY} (a : p≠east v) (b : p≠far v) (c : p≠south v) : turn v p=p := by
  simp [turn,swap,a,b,c]

theorem quiet (v : XY) : turn v v=v := by
  rcases v with ⟨r,c⟩
  apply away <;> simp [east,far,south] <;> omega

theorem sent (v : XY) : turn v (east v)=south v := by simp [turn,swap]


theorem square_eq (ok : Filled n x) :
    Belt.next (Belt.next (Belt.next (Belt.next x (east x.2)) (far x.2))
      (south x.2)) x.2=image (turn x.2) x := by
  refine Prod.ext ?_ (quiet _).symm
  funext i
  have b := ok.1.apart i
  have e : east x.2≠far x.2 := by simp [east,far]; omega
  have a : east x.2≠south x.2 := by simp [east,south]; omega
  have f : far x.2≠south x.2 := by simp [far,south]; omega
  have u : x.2≠east x.2 := by intro h; have := congrArg Prod.snd h; simp [east] at this; omega
  have v : x.2≠far x.2 := by intro h; have := congrArg Prod.snd h; simp [far] at this; omega
  have w : x.2≠south x.2 := by intro h; have := congrArg Prod.fst h; simp [south] at this; omega
  simp only [Belt.next,scatter,image,turn,swap]
  by_cases i1 : x.1 i=east x.2
  · simp [i1,v,w]
  by_cases i2 : x.1 i=far x.2
  · simp [i2,Ne.symm e,a,u.symm,e]
  by_cases i3 : x.1 i=south x.2
  · simp [i3,Ne.symm a,Ne.symm f,v.symm]
  simp [i1,i2,i3,b]

theorem square (ok : Filled n x) (v : XY) (spot : x.2=v)
    (board : InBoard n (far v)) : Walk (RealEdge n) x 4 (image (turn v) x) := by
  subst v
  have inside := ok.1.blank
  have se : InBoard n (east x.2) := by simp only [InBoard,far,east] at *; omega
  have ss : InBoard n (south x.2) := by simp only [InBoard,far,south] at *; omega
  have s : Belt.Solid n x := ok
  obtain ⟨e,oe⟩ := s.take se (.inl ⟨rfl,.inl rfl⟩)
  obtain ⟨f,of'⟩ := oe.take board (.inr ⟨rfl,.inl rfl⟩)
  obtain ⟨w,ow⟩ := of'.take ss (.inl ⟨rfl,.inr rfl⟩)
  obtain ⟨u,_⟩ := ow.take inside (.inr ⟨rfl,.inr rfl⟩)
  rw [←square_eq ok]
  exact .snoc (.snoc (.snoc (.snoc .root e) f) w) u


def patch (b : XY) (p : XY) := p.1≤b.1 ∧ p.2≤b.2

theorem fixed {p v : XY} (a : patch v p) : turn v p=p := by
  apply away
  all_goals
    intro e
    have u := congrArg Prod.fst e
    have w := congrArg Prod.snd e
    simp only [east,far,south,patch] at u w a
    omega

theorem carry (ok : Filled n x) (corner : x.2=(1,1))
    (start : InBoard n z) (fit : InBoard n (far z)) :
    Walk (RealEdge n) x (md (1,1) z+4+md (1,1) z) (image (turn z) x) := by
  have clear (v : XY) (e : md x.2 v+md v z=md x.2 z) : patch z v := by
    rw [corner] at e
    simp only [md,InBoard,patch] at e start ⊢
    omega
  obtain ⟨y,spot,p⟩ := travel ok start clear
  rw [corner] at p
  exact p.loop ok (square (walk_full ok p.path) z spot fit) (inject z) (fun _ h => fixed h)

theorem cheap (ok : Filled n x) (corner : x.2=(1,1))
    (start : InBoard n z) (fit : InBoard n (far z)) :
    score n (image (turn z) x)≤score n x+4 := by
  have he : InBoard n (east z) := by simp only [InBoard,far,east] at start fit ⊢; omega
  have hs : InBoard n (south z) := by simp only [InBoard,far,south] at start fit ⊢; omega
  have ae : east z≠x.2 := by
    intro e
    have p := e.trans corner
    simp only [east,Prod.mk.injEq,InBoard] at start p
    omega
  have af : far z≠x.2 := by
    intro e
    have p := e.trans corner
    simp only [far,Prod.mk.injEq,InBoard] at start p
    omega
  have as' : south z≠x.2 := by
    intro e
    have p := e.trans corner
    simp only [south,Prod.mk.injEq,InBoard] at start p
    omega
  have first := swap_growth ok he fit ae af (by simp [east,far]; omega)
  have secondBlank : (image (swap (east z) (far z)) x).2=x.2 := by
    simp [image,swap,ae.symm,af.symm]
  have second := swap_growth (abstract_filled ok he fit) fit hs
    (by rw [secondBlank]; exact af) (by rw [secondBlank]; exact as') (by simp [far,south]; omega)
  have unit1 : md (east z) (far z)=1 := by simp [md,east,far]; omega
  have unit2 : md (far z) (south z)=1 := by simp [md,far,south]; omega
  rw [unit1] at first
  rw [unit2] at second
  exact Nat.le_trans second (Nat.add_le_add_right first 2)

end Mark
end Geo.Basin
#print axioms Geo.Basin.Mark.carry
#print axioms Geo.Basin.Mark.cheap
