-- SPDX-License-Identifier: MIT
-- 真正输出指定选树的滑步表。计算过程没有最短路搜索，也不读取证明对象。
import ActivationCode
import ForgeCode
import DirectionCode

namespace Upper.Network.Dual
open TileCharge Units
open Physical (RootPlan RootStatic corner0 sideStep emb BothEnds Pos Board Walk)
variable {a : Dual} {d : RootPlan} {i : Bool} {vs : List Nat} {n : Nat} {β : Pos n} {B : Board n}

def netOf (a : Dual) (d : RootPlan) (i : Bool) (vs : List Nat) :=
  a.material d i ++ place d.g a.chart d.D (d.remaining i) vs

def emit (a : Dual) (d : RootPlan) (i : Bool) (vs : List Nat) (β : Pos n) :=
  drive (Unit.dot corner0) (a.netOf d i vs) β

theorem prepared (st : RootStatic d β B) (cover : Complete d)
    (tree : Junction.Tree d.g (d.remaining i) vs) (aok : a.Static d i vs n) :
    let s := a.netOf d i vs
    Exact B s ∧ Packed s ∧ Unit.dot corner0 ∈ s ∧ Reach s (emb β) ∧
      (∀ p, Has s p → On n p) ∧ (¬ Has s (sideStep (!i))) ∧
      6 * total Unit.boxes s + 2 * total Unit.dots s = d.cost i vs + 2 := by
  have board : Exact B (a.material d i) := Exact.contains aok.list st.square st.fixed cover
  have member : Unit.dot corner0 ∈ a.material d i := mem_cat.mpr (.inl (List.mem_cons.mpr (.inl rfl)))
  have seed : Seed a.bank (d.remaining i) (a.material d i) (emb β) := by
    rw [st.home]
    exact heads_start aok.heads
  obtain ⟨count,cost⟩ := budget st aok
  obtain ⟨wire,pack,win,reach,boxes,dots⟩ := layout tree aok.setup seed
  refine ⟨board.no_new boxes,pack,mem_cat.mpr (.inl member),reach,win,?_,?_⟩
  · intro visit
    have near : Adj corner0 (sideStep (!i)) := by cases i <;> simp [Adj,corner0,sideStep,Physical.coord]
    rcases has_cat.mp visit with mat | chain
    · have eq := heads_only aok.noTip mat near
      cases i <;> simp [sideStep,Physical.coord] at eq
    obtain ⟨v,hv,zone⟩ := wire.inside (fun _ h => (aok.setup.ports _ h).1.1)
      aok.setup.depth chain
    exact aok.noStar _ hv _ zone near
  unfold netOf
  rw [total_cat,total_cat,boxes,dots,count,cost,raw_count st tree,toll_free aok.free]
  unfold RootPlan.cost RootPlan.fixed RootPlan.base RootPlan.rate
  omega

theorem emit_ok (st : RootStatic d β B) (cover : Complete d)
    (tree : Junction.Tree d.g (d.remaining i) vs) (aok : a.Static d i vs n) :
    let qs := a.emit d i vs β
    Walk β B β qs id β ∧ qs.length = d.cost i vs ∧ BothEnds β qs i ∧
      sideStep (!i) ∉ (β::qs).map emb := by
  obtain ⟨board,pack,member,reach,win,no,cost⟩ := prepared st cover tree aok
  obtain ⟨run,len,vis⟩ := drive_ok board pack member st.home.symm reach win
  rw [cost] at len
  have eq := Nat.add_right_cancel len
  have avoid := mt (vis (sideStep (!i))).mp no
  exact ⟨run,eq,run.both_ends st.home (by rw [eq]; exact d.cost_pos _ _) avoid,avoid⟩

#print axioms prepared
#print axioms emit_ok
end Upper.Network.Dual

namespace Upper.Forge.Factory
open TileCharge Grid Physical Network
variable {r : Kit} {n m : Nat} {i : Bool} {vs : List Nat} {β : Pos n}
  {w : Wires m} {z : SwitchCost.Bits m}
variable (a : Factory r)

def emit (i : Bool) (vs : List Nat) (β : Pos n) :=
  (a.machine i vs).emit a.kit.plan i vs β

theorem emitted (h : Spec r n) (names : Named r) (alternates : Alternating r)
    (home : emb β = corner0) (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    let qs := a.emit i vs β
    Walk β (a.kit.raw.paint β) β qs id β ∧ qs.length = a.kit.plan.cost i vs ∧
      BothEnds β qs i ∧ sideStep (!i) ∉ (β::qs).map emb :=
  Dual.emit_ok ((a.ready h).static home) a.kit.raw.cover tree
    ((a.assembled h names alternates tree).static (a.ready h) (a.spec h) tree)

#print axioms emitted
theorem real_emit (h : Spec r n) (names : Named r)
    (settings : Marked r (w.tags z)) (agree : Readable r (w.tags z))
    (home : emb β = corner0) (tree : Junction.Tree r.g (r.plan.remaining i) vs) :
    let qs := a.emit i vs β
    Walk β (a.kit.raw.paint β) β qs id β ∧
      qs.length = baseLength a.kit + 2*loss r.bias w z i vs ∧ BothEnds β qs i ∧
      sideStep (!i) ∉ (β::qs).map emb := by
  obtain ⟨path,len,ends,avoid⟩ := a.emitted h names (Readable.alternating settings agree) home tree
  exact ⟨path,len.trans ((a.loaded h names settings agree).cost tree),ends,avoid⟩

theorem emit_optimal (h : Spec r n) (names : Named r)
    (settings : Marked r (w.tags z)) (agree : Readable r (w.tags z))
    (home : emb β = corner0) (tree : Junction.Tree r.g (r.plan.remaining i) vs)
    (bound : m ≤ r.M) :
    ShortestClosed β (a.kit.raw.paint β) (a.emit i vs β) ↔ chosen r w z i vs := by
  have full := a.loaded h names settings agree
  obtain ⟨run,len,ends,avoid⟩ := a.real_emit h names settings agree home tree
  constructor
  · intro best
    refine ⟨tree,?_⟩
    intro j ws alternative
    obtain ⟨walk,dist,_⟩ := a.real_emit h names settings agree home alternative
    have cmp := best.2 _ walk
    rw [len,dist] at cmp
    omega
  intro opt
  exact (full.exact bound home ⟨i,vs,tree⟩ run).mpr ⟨i,vs,opt,len,ends,avoid⟩

theorem emit_reference (h : Spec r n) (names : Named r)
    (settings : Marked r (w.tags z)) (agree : Readable r (w.tags z))
    (home : emb β = corner0) (bias : r.bias = 1)
    (tree : Junction.Tree r.g (r.plan.remaining true) vs) (matchup : z = bits w vs) :
    let qs := a.emit true vs β
    Walk β (a.kit.raw.paint β) β qs id β ∧ qs.length = baseLength a.kit + 2 ∧
      BothEnds β qs true ∧ ProperGeodesics β (a.kit.raw.paint β) qs ∧
      (ShortestClosed β (a.kit.raw.paint β) qs ↔
        ¬ ∃ ws, Junction.Tree r.g (r.plan.remaining false) ws ∧ z = bits w ws) ∧
      ∀ alt, Walk β (a.kit.raw.paint β) β alt id β → alt.length < qs.length →
        alt.length + 2 = qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb := by
  have full := a.loaded h names settings agree
  obtain ⟨run,len,ends,_⟩ := a.real_emit h names settings agree home tree
  have zero := distance_zero.mpr matchup
  simp only [loss,if_true,bias,zero,Nat.add_zero,Nat.mul_one] at len
  have c : (a.emit true vs β).length = a.kit.plan.reference := by
    rw [len]
    unfold RootPlan.reference baseLength
    omega
  have st := full.ready.static home
  refine ⟨run,len,ends,ends.reference_proper st bias c,?_,?_⟩
  · rw [run.reference_optimal st bias c (Dual.upper st a.kit.raw.cover
      (drawn full.spec full.ready full.hardware))]
    apply not_congr
    constructor
    · rintro ⟨ws,tr,d⟩
      exact ⟨ws,tr,(full.correct tr).mp d⟩
    rintro ⟨ws,tr,d⟩
    exact ⟨ws,tr,(full.correct tr).mpr d⟩
  intro alt altW short
  rw [c] at short ⊢
  obtain ⟨eq,e,x,_⟩ := altW.cheaper st bias short
  exact ⟨eq,e,x⟩

#print axioms real_emit
#print axioms emit_optimal
#print axioms emit_reference

-- MARKER
end Upper.Forge.Factory
