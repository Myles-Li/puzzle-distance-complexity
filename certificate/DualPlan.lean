-- SPDX-License-Identifier: MIT
-- 给出 Physical.TreeUpper 所需整盘上界，并同时产生首尾同向的真实解。
import DualSeed

namespace Upper.Network
open TileCharge Units
open Physical (RootPlan RootStatic corner0 sideStep emb BothEnds Pos Board Walk TreeUpper)

namespace Dual

structure Static (a : Dual) (d : RootPlan) (i : Bool) (vs : List Nat) (n : Nat) : Prop where
  heads : a.Heads d i
  setup : Setup d.g a.chart d.D a.bank (d.remaining i) vs (a.material d i) n
  list : Lists (a.material d i) d.marks
  free : ∀ v ∈ vs, d.g.weight v = 0
  quiet : ∀ j, j = d.P ∨ j = d.Q false ∨ j = d.Q true →
    ∀ m, Unit.box m ∈ a.bank j → d.sw.active m = false
  headsFixed : ∀ k, d.sw.active (d.head k).U = false ∧ d.sw.active (d.head k).N = false
  fees : ∀ j ∈ d.rest, Compensated (d.sw.miss vs) (a.bank j)
  noTip : ∀ j ∈ d.ids, ∀ p, Has (a.bank j) p → ¬ Adj corner0 p
  noStar : ∀ v ∈ vs, ∀ p, (a.chart v).zone d.D p → ¬ Adj corner0 p

variable {a : Dual} {d : RootPlan} {i : Bool} {vs : List Nat} {n : Nat} {β : Pos n} {B : Board n}

theorem toll_free {g : Junction.Net} (h : ∀ v ∈ vs, g.weight v = 0) : Junction.toll g vs = 0 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [Junction.toll,h v (by simp),ih (fun w hw => h w (List.mem_cons.mpr (.inr hw))),Nat.zero_add]

theorem flags (aok : a.Static d i vs n) :
    total (score (d.sw.miss vs)) (a.material d i) =
      total Unit.dots (collect a.bank d.rest) := by
  have base : total (score (d.sw.miss vs)) (initial d i) = 0 := by
    apply ignored
    intro m hm
    have h := box_total hm
    rw [(initial_counts d i).1] at h
    omega
  have still (j : Nat) (hj : j = d.P ∨ j = d.Q false ∨ j = d.Q true) :
      total (score (d.sw.miss vs)) (a.bank j) = 0 :=
    ignored _ (fun m hm => by simp [Physical.Switches.miss,aok.quiet j hj m hm])
  have paid : Compensated (d.sw.miss vs) (collect a.bank d.rest) := collect_fee aok.fees
  rw [material,total_cat,base,RootPlan.ids,collect,collect,collect,total_cat,total_cat,total_cat,
    still _ (.inl rfl),still _ (.inr (.inl rfl)),still _ (.inr (.inr rfl)),paid.tally]
  omega

theorem budget (st : RootStatic d β B) (aok : a.Static d i vs n) :
    total Unit.boxes (a.material d i) = d.marks.length ∧
    total Unit.dots (a.material d i) = d.depth + d.tip i + 1 + d.sw.distance vs d.body := by
  obtain ⟨boxes,marks⟩ := tally (d.sw.miss vs) aok.setup.basePack (fresh_of_unique st.unique) aok.list
  have known : flaggedCount (d.sw.miss vs) d.marks = d.sw.distance vs d.body := by
    simp [RootPlan.marks,flaggedCount,Physical.Switches.miss,Physical.Switches.distance,
      (aok.headsFixed false).1,(aok.headsFixed false).2,(aok.headsFixed true).1,(aok.headsFixed true).2]
  rw [known,flags aok] at marks
  refine ⟨boxes,?_⟩
  rw [material,total_cat,pipe_counts aok.heads,marks]
  have num := (initial_counts d i).2
  omega

theorem raw_count (st : RootStatic d β B) (tree : Junction.Tree d.g (d.remaining i) vs) :
    vs.length = d.t := by
  have ids := st.total
  have e := tree.count
  simp [RootPlan.ids,RootPlan.remaining] at ids e
  omega

theorem exact_route (st : RootStatic d β B)
    (cover : ∀ p, d.tube p ≠ none → ∃ m ∈ d.marks, p ∈ m.labels)
    (tree : Junction.Tree d.g (d.remaining i) vs)
    (aok : a.Static d i vs n) :
    ∃ qs, Walk β B β qs id β ∧ qs.length = d.cost i vs ∧ BothEnds β qs i := by
  have board : Exact B (a.material d i) := Exact.contains aok.list st.square st.fixed cover
  have member : Unit.dot corner0 ∈ a.material d i := mem_cat.mpr (.inl (List.mem_cons.mpr (.inl rfl)))
  have seed : Seed a.bank (d.remaining i) (a.material d i) (emb β) := by
    rw [st.home]
    exact heads_start aok.heads
  obtain ⟨count,cost⟩ := budget st aok
  have pos : 2 < 6*total Unit.boxes (a.material d i) + 2*total Unit.dots (a.material d i) := by
    rw [count,RootPlan.marks,List.length_append]
    simp
    omega
  obtain ⟨qs,run,len,x,head,tail,beginAt,last,dir⟩ :=
    terminals (x := sideStep i) tree aok.setup seed board member st.home.symm pos
      (fun p hp e => heads_only aok.noTip hp (by rwa [← st.home]))
      (fun v hv p hp => by rw [st.home]; exact aok.noStar v hv p hp)
  refine ⟨qs,run,?_,x,head,tail,dir,beginAt,last⟩
  rw [count,cost,raw_count st tree,toll_free aok.free] at len
  unfold RootPlan.cost RootPlan.fixed RootPlan.base RootPlan.rate
  omega

-- 根的上下界接口至此消去了给定走法的假设。
theorem upper (st : RootStatic d β B)
    (cover : ∀ p, d.tube p ≠ none → ∃ m ∈ d.marks, p ∈ m.labels)
    (drawing : ∀ j ws, Junction.Tree d.g (d.remaining j) ws → ∃ a : Dual, a.Static d j ws n) :
    TreeUpper d β B := by
  intro j ws tree
  obtain ⟨a,aok⟩ := drawing _ _ tree
  obtain ⟨qs,w,c,_⟩ := exact_route st cover tree aok
  exact ⟨qs,w,Nat.le_of_eq c⟩

#print axioms budget
#print axioms exact_route
#print axioms upper
end Dual
end Upper.Network
