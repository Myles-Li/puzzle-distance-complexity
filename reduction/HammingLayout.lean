-- SPDX-License-Identifier: MIT
import HammingCompile
import SliderChain
import DualPlan

/-! 实盘计费与标记位直接联接。没有给定解长或最短距离的假设。
    双端头作等价根，bias=0，两个方向的启动费用一致。 -/
namespace PuzzleLogic
open SwitchCost TileCharge
open Physical (Pos Board RootPlan RootStatic Walk Switches)
variable {s n K : Nat}

def Listed (r : RootPlan) (pin : Fin s → Bool → Nat) (z : Bits s) : Prop :=
  ∃ (quiet : List Mark) (live : Fin s → Mark),
    r.body=quiet++(indices s).map live ∧
    (∀ m, m∈quiet → r.sw.active m=false) ∧
    (∀ i, r.sw.active (live i)=true) ∧
    (∀ i, r.sw.want (live i)=pin i (z i))

def Chosen (pin : Fin s → Bool → Nat) (vs : List Nat) (q : Bits s) :=
  ∀ i b, pin i b∈vs ↔ b=q i

theorem skip_plain (sw : Switches) (vs : List Nat) (quiet rest : List Mark)
    (none : ∀ m, m∈quiet → sw.active m=false) :
    flaggedCount (sw.miss vs) (quiet++rest) = flaggedCount (sw.miss vs) rest := by
  induction quiet with
  | nil => rfl
  | cons m quiet ih =>
    have first := none m (by simp)
    have tail := ih (fun i t => none i (by simp [t]))
    rw [List.cons_append,flaggedCount,tail]
    simp [Switches.miss,first]

theorem active_count (f : Mark → Bool) (live : Fin s → Mark) :
    flaggedCount f ((indices s).map live)=total s (fun i => (f (live i)).toNat) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [indices,List.map_cons,flaggedCount,List.map_map,ih,total]
    cases f (live 0) <;> rfl

theorem listed_distance {r : RootPlan} {pin : Fin s → Bool → Nat}
    {z q : Bits s} {vs : List Nat} (list : Listed r pin z) (bits : Chosen pin vs q) :
    r.sw.distance vs r.body=distance z q := by
  obtain ⟨quiet,live,eq,off,on,tag⟩ := list
  rw [Switches.distance,eq,skip_plain _ _ _ _ off,active_count]
  unfold distance count
  apply congrArg (total s)
  funext i
  simp only [Switches.miss,on,tag,Bool.true_and,miss]
  by_cases ok : pin i (z i)∈vs
  · have e := (bits _ _).mp ok
    rw [show decide (pin i (z i) ∉ vs)=false by simp [ok],e]
    cases q i <;> rfl
  have e : z i≠q i := fun h => ok ((bits _ _).mpr h)
  rw [show decide (pin i (z i) ∉ vs)=true by simp [ok]]
  cases h : z i <;> cases k : q i <;> simp [h,k] at e ⊢

def startCost (r : RootPlan) :=
  r.base + 2*(r.fixed+r.depth+1900*r.scale)

theorem zero_bias {r : RootPlan} {pin : Fin s → Bool → Nat}
    {z q : Bits s} {vs : List Nat} (bias : r.bias=0) (list : Listed r pin z)
    (bits : Chosen pin vs q) (i : Bool) :
    r.cost i vs=startCost r+2*distance z q := by
  rw [RootPlan.cost,RootPlan.tip,bias,listed_distance list bits]
  unfold startCost
  cases i <;> simp <;> omega

theorem limit_cost {r : RootPlan} (enough : s≤r.M) :
    startCost r+2*s≤r.limit := by
  unfold startCost RootPlan.limit RootPlan.allowance RootPlan.depth RootPlan.scale
  omega

section Actual
variable {I G T : Type} [DecidableEq I] [DecidableEq G] [DecidableEq T]
         {net : AIG.Circuit I G} {is : DirectedTRVB.Enum I} {gs : DirectedTRVB.Enum G}
         {wire : ArcNet.Network T} {φ : AIG.Vertex I G → T}
         {β : Pos n} {B : Bits s → Board n} {r : Bits s → RootPlan}

def pinName (p : AIG.Program net is gs wire φ) (root : I) (mark : Fin s → I)
    (i : Fin s) (b : Bool) :=
  DirectedTRVB.tagged (AIG.idsOf p root) (AIG.markAt φ root) (mark i,b)

def AIGModel (l : AIG.Layers net) (mark : Fin s → I) (q : Bits s) (x : I → Bool) :=
  AIG.eval l x=true ∧ ∀ i, x (mark i)=q i

/-- 条件全是输入电路和两种静态排布之间的编号、覆盖、规模及材料要求。
    造路只需原电路真输入所产生的标准树，不要求任意树都能生成绘图。 -/
structure Sheets (l : AIG.Layers net) (p : AIG.Program net is gs wire φ)
    (root : I) (mark : Fin s → I) (β : Pos n) (B : Bits s → Board n)
    (r : Bits s → RootPlan) (K : Nat) : Prop where
  index : ∀ z, Physical.Logic.Index (r z) p root
  fixed : ∀ z, RootStatic (r z) β (B z)
  cover : ∀ z c, (r z).tube c ≠ none → ∃ m ∈ (r z).marks, c ∈ m.labels
  bias : ∀ z, (r z).bias=0
  room : ∀ z, s≤(r z).M
  cost : ∀ z, startCost (r z)=K
  layout : ∀ z, Listed (r z) (pinName p root mark) z
  sites : ∀ z x, AIG.eval l x=true → ∃ a : Upper.Network.Dual,
    a.Static (r z) (x root) (AIG.witness l p root (r z).g.weight x) n

variable {l : AIG.Layers net} {p : AIG.Program net is gs wire φ}
         {root : I} {mark : Fin s → I}

theorem Sheets.constructEnds (u : Sheets l p root mark β B r K)
    (z q : Bits s) (x : I → Bool) (sat : AIGModel l mark q x) :
    ∃ w, Walk β (B z) β w id β ∧ w.length=K+2*distance z q ∧
      Physical.BothEnds β w (x root) := by
  obtain ⟨tree,_,labels⟩ := (u.index z).to_tree l sat.1
  obtain ⟨a,ok⟩ := u.sites z x sat.1
  obtain ⟨qs,h,c,ends⟩ := Upper.Network.Dual.exact_route (u.fixed z) (u.cover z) tree ok
  have chosen : Chosen (pinName p root mark) (AIG.witness l p root (r z).g.weight x) q := by
    intro i b
    rw [←sat.2 i]
    exact labels (mark i) b
  exact ⟨qs,h,c.trans (by rw [zero_bias (u.bias z) (u.layout z) chosen,u.cost]),ends⟩

theorem Sheets.construct (u : Sheets l p root mark β B r K)
    (z q : Bits s) (x : I → Bool) (sat : AIGModel l mark q x) :
    ∃ w, Walk β (B z) β w id β ∧ w.length=K+2*distance z q := by
  obtain ⟨w,h,c,_⟩ := u.constructEnds z q x sat
  exact ⟨w,h,c⟩

theorem Sheets.extractEnds (u : Sheets l p root mark β B r K) (z : Bits s)
    (w : List (Pos n)) (h : Walk β (B z) β w id β) (lim : w.length≤K+2*s) :
    ∃ q x, AIGModel l mark q x ∧ K+2*distance z q≤w.length ∧
      (K+2*distance z q=w.length → Physical.BothEnds β w (x root) ∧
        Physical.sideStep (!(x root)) ∉ (β::w).map Physical.emb) := by
  have budget := limit_cost (u.room z)
  rw [u.cost] at budget
  obtain ⟨x,vs,sat,tags,_,_,lower,avoid⟩ := Physical.Logic.route_to_input l (u.index z)
    h (u.fixed z) (Nat.le_trans lim budget)
  let q := fun i => x (mark i)
  have chosen : Chosen (pinName p root mark) vs q := fun i b => tags (mark i) b
  have positive := (r z).cost_pos (x root) vs
  rw [zero_bias (u.bias z) (u.layout z) chosen,u.cost] at lower avoid positive
  refine ⟨q,x,⟨sat,fun _ => rfl⟩,lower,?_⟩
  intro e
  exact ⟨h.both_ends (u.fixed z).home (by omega) (avoid e),avoid e⟩

theorem Sheets.extract (u : Sheets l p root mark β B r K) (z : Bits s)
    (w : List (Pos n)) (h : Walk β (B z) β w id β) (lim : w.length≤K+2*s) :
    ∃ q x, AIGModel l mark q x ∧ K+2*distance z q≤w.length := by
  obtain ⟨q,x,t,l,_⟩ := u.extractEnds z w h lim
  exact ⟨q,x,t,l⟩

theorem Sheets.embed (u : Sheets l p root mark β B r K) :
    Embed (physical β) (AIGModel l mark) K B :=
  ⟨u.construct,u.extract⟩

end Actual

#print axioms listed_distance
#print axioms zero_bias
#print axioms limit_cost
#print axioms Sheets.construct
#print axioms Sheets.extract
#print axioms Sheets.embed
end PuzzleLogic
