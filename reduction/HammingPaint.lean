-- SPDX-License-Identifier: MIT
import HammingJoin

/-! 由两个对角门的微块坐标直接推出逐格候选表。
    同一块地砖在 0 和 1 的朝向下门对换，旋转方向亦交换。
    保持其余方块不动即足以导出 Gates 的各项标签式。 -/
namespace PuzzleLogic
open SwitchCost TileCharge
open Physical (Pos Board RootPlan RootStatic Square Contains emb)
open Upper (index index_emb emb_index On)
variable {s n : Nat} {β : Pos n} {A B : Board n} {m : Mark}

def opposite (m : Mark) : Mark := ⟨m.lo,!m.fx,!m.fy,!m.rev⟩
def orient (m : Mark) (b : Bool) : Mark := if b then opposite m else m

theorem oppositeCells (m : Mark) :
    (opposite m).a=m.g ∧ (opposite m).b=m.b ∧
    (opposite m).d=m.d ∧ (opposite m).g=m.a := by
  rcases m with ⟨o,x,y,t⟩
  cases x <;> cases y <;> cases t <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem tileRelation (o : Cell) (z : Bool) :
    orient (Upper.Diagonal.bridge o false) z=Upper.Diagonal.bridge o z := by
  cases z <;> rfl

theorem sameCells (m : Mark) (b : Bool) (p : Cell) :
    p∈(orient m b).labels ↔ p∈m.labels := by
  obtain ⟨a,c,d,g⟩ := oppositeCells m
  cases b
  · rfl
  simp [orient,Mark.labels,a,c,d,g,or_assoc,or_comm,or_left_comm]

theorem containsAt {x y : Cell} (β : Pos n) (h : Contains A x y) :
    A (index β y)=index β x := by
  obtain ⟨i,rfl,rfl⟩ := h
  rw [index_emb,index_emb]

theorem knownLabel {x y : Cell} {p : Pos n} (h : Contains A x y) (e : emb p=y) :
    emb (A p)=x := by
  obtain ⟨q,loc,t⟩ := h
  rw [Physical.emb_inj (e.trans loc.symm)]
  exact t

theorem fixedSquare (h : Square A m) (u : Square B m) {p : Pos n} (v : emb p∈m.labels) :
    A p=B p := by
  simp [Mark.labels] at v
  obtain ⟨ab,bd,da,gg⟩ := h
  obtain ⟨ab',bd',da',gg'⟩ := u
  apply Physical.emb_inj
  rcases v with e | e | e | e
  · exact (knownLabel da e).trans (knownLabel da' e).symm
  · exact (knownLabel ab e).trans (knownLabel ab' e).symm
  · exact (knownLabel bd e).trans (knownLabel bd' e).symm
  exact (knownLabel gg e).trans (knownLabel gg' e).symm

theorem actualLabels (β : Pos n) {z : Bool} (h : Square A (orient m z)) :
    A (index β m.g)=(if z then index β m.d else index β m.g) ∧
    A (index β m.b)=(if z then index β m.g else index β m.a) ∧
    A (index β m.a)=(if z then index β m.a else index β m.d) ∧
    A (index β m.d)=index β m.b := by
  obtain ⟨a,b,d,g⟩ := oppositeCells m
  cases z
  · exact ⟨containsAt β h.2.2.2,containsAt β h.1,containsAt β h.2.2.1,containsAt β h.2.1⟩
  simp only [orient,if_true,Square,a,b,d,g] at h
  exact ⟨containsAt β h.2.2.1,containsAt β h.1,containsAt β h.2.2.2,containsAt β h.2.1⟩

theorem squareSites (h : Square A m) :
    On n m.a ∧ On n m.b ∧ On n m.d ∧ On n m.g := by
  have target {x y} (u : Contains A x y) : On n y := by
    obtain ⟨p,e,_⟩ := u
    exact ⟨p,e⟩
  exact ⟨target h.2.2.1,target h.1,target h.2.1,target h.2.2.2⟩

theorem distinctSites (β : Pos n) (h : Square A m) :
    index β m.g ≠ index β m.d ∧ index β m.g ≠ index β m.b ∧
    index β m.b ≠ index β m.a ∧ index β m.g ≠ index β m.a := by
  obtain ⟨a,b,d,g⟩ := squareSites h
  have neq {x y} (u : On n x) (v : On n y) (ne : x≠y) : index β x≠index β y := by
    intro eq
    have q := congrArg emb eq
    rw [emb_index β u,emb_index β v] at q
    exact ne q
  have e := m.distances
  have out := e.2.2.2
  simp [Mark.support] at out
  have ba : m.b≠m.a := by
    intro same
    have res := e.1
    rw [same] at res
    simp [MD] at res
  exact ⟨neq g d out.2.2,neq g b out.2.1,neq b a ba,neq g a out.1⟩

structure Paint (r : Bits s → RootPlan) where
  plain : List Mark
  live : Fin s → Mark
  heads : ∀ z, (r z).head=(r (zeros s)).head
  bodies : ∀ z, (r z).body=plain++(indices s).map (fun i => orient (live i) (z i))

namespace Paint
variable {r : Bits s → RootPlan} {d : Bits s → Board n} (p : Paint r)

def shared : List Mark :=
  [(r (zeros s)).head false |>.U,(r (zeros s)).head false |>.N,
   (r (zeros s)).head true |>.U,(r (zeros s)).head true |>.N] ++ p.plain

theorem members (z : Bits s) (q : Mark) :
    q ∈ (r z).marks ↔ q∈p.shared ∨ ∃ i, orient (p.live i) (z i)=q := by
  rw [RootPlan.marks,p.heads,p.bodies,shared]
  simp only [in_join,List.mem_map,in_indices,true_and,or_assoc]

theorem equalSize (z : Bits s) :
    (r z).marks.length = 4+p.plain.length+s := by
  rw [RootPlan.marks,p.bodies]
  simp
  omega

theorem liveAt (st : ∀ z, RootStatic (r z) β (d z)) (z : Bits s) (i : Fin s) : Square (d z) (orient (p.live i) (z i)) :=
  (st z).square _ ((p.members _ _).mpr (.inr ⟨i,rfl⟩))

theorem plainAt (st : ∀ z, RootStatic (r z) β (d z)) (i : Fin s) : Square (d (zeros s)) (p.live i) :=
  p.liveAt st _ i

theorem sameAway (st : ∀ z, RootStatic (r z) β (d z))
    (cover : ∀ z x, (r z).tube x ≠ none → ∃ m ∈ (r z).marks, x ∈ m.labels) (u : Pos n)
    (away : ∀ i, u≠index β (p.live i).g ∧ u≠index β (p.live i).b ∧ u≠index β (p.live i).a)
    (x y : Bits s) : d x u=d y u := by
  by_cases stable : ∃ m, m∈p.shared ∧ emb u∈m.labels
  · obtain ⟨m,h,t⟩ := stable
    exact fixedSquare ((st x).square m ((p.members _ _).mpr (.inl h)))
      ((st y).square m ((p.members _ _).mpr (.inl h))) t
  by_cases movable : ∃ i, emb u∈(p.live i).labels
  · obtain ⟨i,t⟩ := movable
    have atSite {q} (e : emb u=q) : u=index β q := by rw [←e,index_emb]
    have f : u=index β (p.live i).d := by
      simp [Mark.labels] at t
      rcases t with t | t | t | t
      · exact False.elim ((away i).2.2 (atSite t))
      · exact False.elim ((away i).2.1 (atSite t))
      · exact atSite t
      exact False.elim ((away i).1 (atSite t))
    rw [f,(actualLabels β (p.liveAt st x i)).2.2.2,(actualLabels β (p.liveAt st y i)).2.2.2]
  have still (z : Bits s) : d z u=u := by
    apply (st z).fixed
    apply Classical.byContradiction
    intro ne
    obtain ⟨m,h,e⟩ := cover z _ ne
    rcases (p.members _ _).mp h with fixed | ⟨i,rfl⟩
    · exact stable ⟨m,fixed,e⟩
    exact movable ⟨i,(sameCells _ _ _).mp e⟩
  exact (still x).trans (still y).symm

def gates (st : ∀ z, RootStatic (r z) β (d z))
    (cover : ∀ z x, (r z).tube x ≠ none → ∃ m ∈ (r z).marks, x ∈ m.labels) : Gates d where
  A i := index β (p.live i).g
  B i := index β (p.live i).b
  C i := index β (p.live i).a
  D i := index β (p.live i).d
  diff i := (distinctSites β (p.plainAt st i)).1
  ab i := (distinctSites β (p.plainAt st i)).2.1
  bc i := (distinctSites β (p.plainAt st i)).2.2.1
  ac i := (distinctSites β (p.plainAt st i)).2.2.2
  a z i := (actualLabels β (p.liveAt st z i)).1
  b' z i := (actualLabels β (p.liveAt st z i)).2.1
  c z i := (actualLabels β (p.liveAt st z i)).2.2.1
  d z i := (actualLabels β (p.liveAt st z i)).2.2.2
  static := p.sameAway st cover

end Paint

#print axioms tileRelation
#print axioms actualLabels
#print axioms Paint.gates
end PuzzleLogic
