-- SPDX-License-Identifier: MIT
import GridCluster

/-!
按“最短路真段替换图是否连通”计数。固定默认方向零可保数转为
不连通计数，固定默认方向一可保数转为连通计数。两种版本的全部
补全均可达，其真段替换图为一个团或两个非空团的不交并。
-/
namespace Grid.Census
open Physical PuzzleLogic SwitchCost TileNet TileNet.Tie

variable {m q a n : Nat} {Y : Type} {c : Bool} {R : Data m q Y}
    {P : Bits m → Prop} {p : Panel (width m q+q)}

def Test (c : Bool) (β : Pos n) (A : Board n) :=
  if c then PuzzleLogic.Reach (ordinary β) A ∧ ¬Disconnected β A else Disconnected β A

def graphTally (o : Offer) (c : Bool) (k : Nat) :=
  Number (fun A => o.fill A ∧ Test c o.blank A) k

def TwoSides (c : Bool) (o : Offer) :=
  ∀ A, o.fill A → Via o.blank A c ∧ FixedEnds o.blank A ∧
    ∀ u v, Optimal o.rule A u → Optimal o.rule A v → ∀ i j, Starts u i → Starts v j →
      (Edge o.blank u v ↔ i=j) ∧ (Connected o.blank A u v ↔ i=j)

theorem ends (h : Decides R P) (g : Oriented p (loaded c R) Prod.fst)
    (w : Word m q) : FixedEnds p.blank (Face.entry p (zeros q) w) := by
  intro u opt
  obtain ⟨z,x,_,_,mark⟩ := g.decode (loaded_live h c) (ticket w) u opt
  exact ⟨x.1,mark⟩

theorem connections (h : Decides R P) (g : Oriented p (loaded c R) Prod.fst) :
    TwoSides c (Face.mask p (zeros q)) := by
  intro A ok
  obtain ⟨w,rfl⟩ := (Face.cube g.complete _).onto A ok
  refine ⟨(allowed h g w c).mpr (.inl rfl),ends h g w,?_⟩
  intro u v s t i j x y
  exact link p.corner (closedHole (g.complete.reaches (ticket w))) (ends h g w) s t x y

theorem analyze (h : Decides R P) (g : Oriented p (loaded c R) Prod.fst)
    (w : Word m q) : Test c p.blank (Face.entry p (zeros q) w) ↔ Reads q P w := by
  have closed : Face.entry p (zeros q) w p.blank=p.blank :=
    closedHole (g.complete.reaches (ticket w))
  have reachable : PuzzleLogic.Reach (ordinary p.blank) (Face.entry p (zeros q) w) := by
    obtain ⟨u,b,_⟩ := (allowed h g w c).mpr (.inl rfl)
    exact ⟨u,b.1⟩
  rw [Test,both_ways p.corner closed (ends h g w),allowed h g w false,allowed h g w true]
  cases c <;> simp [reachable]

theorem same_number (h : Decides R P) (g : Oriented p (loaded c R) Prod.fst) (k : Nat) :
    graphTally (Face.mask p (zeros q)) c k ↔ Number P k :=
  ((Face.cube g.complete (zeros q)).parsimonious (analyze h g) _).trans (count_reads q P _)

#print axioms connections
#print axioms analyze
#print axioms same_number

def graphs (c : Bool) (t : ListOf m q a) (out : Process m q) :=
  Face.mask (rich c m q _ (combined t (post m q out))) (zeros q)

theorem graph_count (c : Bool) (t : ListOf m q a) (out : Process m q) :
    let o := graphs c t out
    o.Legal (width m q) ∧ TwoSides c o ∧
      ∀ k, graphTally o c k ↔ Number (accepts t out) k := by
  have g := rich_ok c (combined t (post m q out))
  have h := computed t (post m q out) (determined _)
  rw [←semantics]
  exact ⟨Face.legal g.complete _,connections h g,same_number h g⟩

#print axioms graphs
#print axioms graph_count

open TileNet.Frame

/-- 方向版的根位同样只占一个输入。保留独立的预算参数，便于代入公式上界。 -/
theorem direct_bounded (f : Form (PuzzleLogic.Raw m a)) (r s : Nat)
    (aux : a≤r) (sz : f.size≤s) :
    (Grid.direct f).side ≤ degreeFive m r s := by
  let t := 21+3*(m+r+1)+156*s
  let x := 500 + 100*t + 200*(t*t)
  let l := (control f).net
  let i := rawEnum m a
  let g := (control f).gates
  let u := AIG.ports i g
  have le : u ≤ t := by
    dsimp only [u,t,i,g]
    rw [AIG.ports,raw_size]
    have := (control_size f).1
    omega
  have sq := Nat.mul_le_mul le le
  have h := Site.fits l i g none
  have ht : Site.outerBound i g ≤ x := by
    change 500+100*u+200*(u*u) ≤ 500+100*t+200*(t*t)
    omega
  have height : Site.wide l i g none+1 ≤ 2*x+1 := by
    have bound := Nat.le_trans h ht
    unfold Site.wide
    omega
  have count := AIG.Frame.names_cap l i g none
  change (closedData (Grid.route f).q).seq.length + 1 ≤ 10*(u*u) at count
  have gates : 4*(closedData (Grid.route f).q).seq.length+2 ≤ 40*(t*t) := by omega
  exact Nat.le_trans (closedSpan_le (Grid.route f).q m (Site.wide l i g none))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ gates) height))

def budgetNodes (m q k tree wires : Nat) :=
  let d := width m q
  q*(k+3) + 2*(tree+3*wires) + d*(d*10+2) + d*4 + 27

def budgetWidth (m q a k tree wires : Nat) :=
  degreeFive (width m q+q) (m+a*q+2*wires+2) (budgetNodes m q k tree wires)

/-- 四种保数归约共用完全显式的多项式边长界。 -/
theorem count_budget (t : ListOf m q a) (out : Process m q)
    (k : Nat) (bound : ∀ i, (t i).size ≤ k) :
    let side := budgetWidth m q a k out.treeCost out.wireCount
    (result t out).n ≤ side ∧ ∀ c, (graphs c t out).n ≤ side := by
  let M := m+a*q+2*out.wireCount+2
  let body := combined t (post m q out)
  let f := relay m q _ body
  let B := budgetNodes m q k out.treeCost out.wireCount
  have aux : 1 + Paper m (Slots q a (Extra out)) ≤ M := by
    dsimp only [M,Paper,Slots,Extra]
    rw [(opposite_cost out).1]
    omega
  have sz : f.size+8 ≤ B := by
    have rel := relay_size body
    have core := length t (post m q out) k bound
    rw [post_size] at core
    dsimp only [f,body,B,budgetNodes]
    dsimp only [body] at rel
    omega
  constructor
  · exact direct_bounded f M B (by omega) (by omega)
  intro c
  exact direct_bounded (flex c f) M B aux (by rw [flex_size]; exact sz)

#print axioms direct_bounded
#print axioms count_budget

end Grid.Census
