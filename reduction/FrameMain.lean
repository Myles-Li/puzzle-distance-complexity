-- SPDX-License-Identifier: MIT
import FrameArcs
import RibbonRoot

/-! 任意根优先、各变量有出现位置的正恰一真公式的整数主框。
    AIG 实例不需要额外承诺，根顺序和所有出现位置都由语法推出。 -/
namespace RibbonLayout.Frame
open TileCharge Ribbon Bosboom Path
variable {X C : Type} {u : FrameSpec X C}
variable [DecidableEq X] [DecidableEq C]
variable (a : Axes u) (n : Nat) {e f : FrameArc X C} {p q : Cell}

def drawing : FrameDrawing X C := ⟨loc a n,route a n⟩

theorem classify (h : (route a n e).Has p) :
    ((route a n e).End p ∧ (p=origin ∨ ∃ v, p=loc a n v)) ∨ Zone a n p e := by
  obtain ⟨i,t,rfl⟩ := h
  have s := fit a n e
  by_cases start : i=0
  · subst i
    refine .inl ⟨.inl rfl,?_⟩
    change (route a n e).start=origin ∨ ∃ v, (route a n e).start=loc a n v
    rw [s.start,fromPt]
    split
    · exact .inl rfl
    exact .inr ⟨_,rfl⟩
  by_cases last : i=(route a n e).len
  · subst i
    exact .inl ⟨.inr rfl,.inr ⟨_,s.stop⟩⟩
  exact .inr (s.zone _ ⟨i,by omega,by omega,rfl⟩)

theorem alone (h : (route a n e).Has p) (k : Zone a n p f) : e=f := by
  rcases classify a n h with ⟨_,rfl|⟨v,rfl⟩⟩|s
  · exact False.elim (k.off a n rfl)
  · exact False.elim (k.noVertex a n v rfl)
  exact s.unique a n k

theorem meeting (h : (route a n e).Has p) (g : (route a n f).Has p) (ne : e≠f) :
    (route a n e).End p ∧ (route a n f).End p := by
  have left := (classify a n h).resolve_right (fun m => ne (alone a n g m).symm)
  have right := (classify a n g).resolve_right (fun m => ne (alone a n h m))
  exact ⟨left.1,right.1⟩

theorem unit_zone (h : (route a n e).At p q) : Zone a n p e ∨ Zone a n q e := by
  obtain ⟨i,t,r⟩ := h
  have s := fit a n e
  have b := s.wide
  have alt : Zone a n ((route a n e).pos i) e ∨ Zone a n ((route a n e).pos (i+1)) e := by
    by_cases z : i=0
    · exact .inr (s.zone _ ⟨i+1,by omega,by omega,rfl⟩)
    exact .inl (s.zone _ ⟨i,by omega,t,rfl⟩)
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact alt
  exact alt.symm

theorem owner (h : (route a n e).At p q) (g : (route a n f).At p q) : e=f := by
  obtain ⟨i,t,r⟩ := h
  have x : (route a n e).Has ((route a n e).pos i) := ⟨i,by omega,rfl⟩
  have y : (route a n e).Has ((route a n e).pos (i+1)) := ⟨i+1,t,rfl⟩
  rcases r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (unit_zone a n g).elim (alone a n x) (alone a n y)
  exact (unit_zone a n g).elim (alone a n y) (alone a n x)

theorem bound (h : (route a n e).Has p) : InBox (frameBound u.columns n) p := by
  rcases classify a n h with ⟨_,rfl|⟨v,rfl⟩⟩|s
  · simp [InBox,origin,frameBound,H]; omega
  · exact (vertex_bounds a n v).1
  exact s.bounds a n

theorem rootLine :
    route a n (.link (.var u.root))=stem := by simp [route]

theorem west :
    (route a n (.link (.var u.root))).last =
      ((loc a n (.varIn u.root)).1-1,(loc a n (.varIn u.root)).2) := by
  rw [rootLine]
  change stem.last=(xIn a u.root-1,yTop)
  rw [xIn,a.first]
  rfl

theorem eastward :
    (route a n (.entry u.root)).first =
      ((loc a n (.varIn u.root)).1+1,(loc a n (.varIn u.root)).2) := by
  change (rowLine (xIn a u.root,yTop) (topPort (u.topColumn (u.initial u.root)) 0)).first=
    (xIn a u.root+1,yTop)
  rw [xIn,a.enter,a.first]
  rfl

theorem valid : (drawing a n).Valid u n where
  vertices v := (vertex_bounds a n v).1
  off v := (vertex_bounds a n v).2
  unique := vertex_unique a n
  simple e := (fit a n e).simple
  bounds _ _ := bound a n
  head e := (fit a n e).start
  tail e := (fit a n e).stop
  inner e x t := ⟨((fit a n e).zone x t).off a n,((fit a n e).zone x t).noVertex a n⟩
  meet _ _ _ := meeting a n
  owner _ _ _ _ := owner a n
  avoid e x t := ((fit a n e).zone x t).noBelt a n
  clear v := by
    change ¬((loc a n v).1≤200+100*(u.columns:Int) ∧ yTop<(loc a n v).2 ∧
      (loc a n v).2<yBottom n)
    have := vertex_track a n v
    omega
  up _ _ := rfl
  down _ _ := rfl
  root := by change (route a n (.link (.var u.root))).first=east; rw [rootLine]; rfl
  west := west a n
  north := by
    change (roof (xIn a u.root) (xOut a u.root)).first=(xIn a u.root,yTop-1)
    rw [roof,first,join_left _ (by rw [join_len]; change 1≤30+_; omega),
      join_left _ (by change 1≤(30:Nat); decide)]
    rfl
  right := eastward a n

#print axioms valid

variable {I G : Type} [DecidableEq I] [DecidableEq G]
variable (d : AIG.Circuit I G) (is : DirectedTRVB.Enum I) (gs : DirectedTRVB.Enum G) (z : I)

def aigSpec := spec (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)
  (AIG.Frame.anchor z) AIG.first

def aigAxes : Axes (aigSpec d is gs z) :=
  axes (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)
    (AIG.Frame.anchor z) AIG.first (inhabitedPositive (AIG.cnf d)) (AIG.Frame.head is gs z)

def aig := drawing (aigAxes d is gs z) (AIG.Frame.grid d is gs z).length

theorem aigValid : (aig d is gs z).Valid (aigSpec d is gs z) (AIG.Frame.grid d is gs z).length :=
  valid _ _

theorem aigColumns : (aigSpec d is gs z).columns=AIG.ports is gs := by
  change (slots (AIG.constraints is gs)).seq.length=_
  rw [slots_len,(AIG.sizes is gs).2,AIG.ports]
  omega

set_option synthInstance.maxSize 4096

theorem top_irrel (d g : DecidableEq X) (e h : DecidableEq C) (p q : DecidableEq (Port C))
    (f : Formula X C) (xs : DirectedTRVB.Enum X) (cs : DirectedTRVB.Enum C) (z : Port C) :
    @pos _ p z (@Ribbon.top _ _ d e f xs cs).seq =
    @pos _ q z (@Ribbon.top _ _ g h f xs cs).seq := by
  have one {T : Type} (r s : DecidableEq T) : r=s :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  rw [one d g,one e h,one p q]

theorem aigTop (t : Port (AIG.Constraint I G)) :
    (aigSpec d is gs z).topColumn t =
    pos t (Ribbon.top (AIG.formula d) (AIG.Frame.inputs is gs z) (AIG.constraints is gs)).seq := by
  change @pos _ _ _ _ = _
  apply top_irrel

theorem aigBottom (t : Port (AIG.Constraint I G)) :
    (aigSpec d is gs z).botColumn t+1+pos t (slots (AIG.constraints is gs)).seq =
    (aigSpec d is gs z).columns := by
  have := pos_lt ((slots (AIG.constraints is gs)).every t)
  change lowerColumn (AIG.constraints is gs) t+1+_= (slots (AIG.constraints is gs)).seq.length
  unfold lowerColumn
  omega

#print axioms aigValid
#print axioms aigColumns

end RibbonLayout.Frame
