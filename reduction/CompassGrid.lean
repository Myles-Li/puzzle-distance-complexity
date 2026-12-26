-- SPDX-License-Identifier: MIT
import HammingCompass
import GridEmit

/-! 直接从询问树制造普通方盘。无需传入几何、可达性或解长的假设。
    写出两个首步的等长备用解上界，并证明每条最优解强制使用真实输出位。
    同时给共同首步的模拟，全部补全等距。 -/
namespace Grid.Compass
open Physical TileCharge PuzzleLogic SwitchCost TileNet.Frame
variable {m r k a t B : Nat}

theorem direct_degree (f : Form (PuzzleLogic.Raw m r)) :
    (direct f).side ≤ degreeFive m r f.size := by
  let t := 21+3*(m+r+1)+156*f.size
  let x := 500 + 100*t + 200*(t*t)
  let d := (control f).net
  let i := rawEnum m r
  let g := (control f).gates
  let z := AIG.ports i g
  have le : z ≤ t := by
    dsimp only [z,t,i,g]
    rw [AIG.ports,raw_size]
    have := (control_size f).1
    omega
  have sq := Nat.mul_le_mul le le
  have h := Site.fits d i g none
  have ht : Site.outerBound i g ≤ x := by
    change 500+100*z+200*(z*z) ≤ 500+100*t+200*(t*t)
    omega
  have height : Site.wide d i g none+1 ≤ 2*x+1 := by
    have bound := Nat.le_trans h ht
    unfold Site.wide
    omega
  have count := AIG.Frame.names_cap d i g none
  change (closedData (route f).q).seq.length + 1 ≤ 10*(z*z) at count
  have gates : 4*(closedData (route f).q).seq.length+2 ≤ 40*(t*t) := by omega
  exact Nat.le_trans (closedSpan_le (route f).q m (Site.wide d i g none))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ gates) height))

theorem degree_mono {n s : Nat} (hm : m≤n) (hs : r≤s) (a : Nat) :
    degreeFive m a r ≤ degreeFive n a s := by
  let c := fun m r => 21 + 3*(m+a+1)+156*r
  have u : c m r ≤ c n s := by dsimp only [c]; omega
  have q := Nat.mul_le_mul u u
  have z : 500+100*c m r+200*(c m r*c m r) ≤ 500+100*c n s+200*(c n s*c n s) := by omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.succ_le_succ hm) (Nat.mul_le_mul_left _ q))
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _))

def choiceBoundSize (B k t : Nat) := BoundNP B k t+BoundTable B k+2*B+9

theorem sizeLimit (tree : Questions (Fin a) Empty k) (out : Bits k → Bool)
    (h : TreeBound t tree) (limit : 2^k≤B) :
    (direct (choiceForm tree out)).side ≤ degreeFive B (HistSize k a) (choiceBoundSize B k t) := by
  have w : maxAnswer k≤B := by unfold maxAnswer; omega
  have u : TableSize k≤BoundTable B k :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ limit) _
  have v : NPSize k t≤BoundNP B k t := Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_right _ limit)
      (Nat.mul_le_mul w (Nat.add_le_add_right u _))) _
  have b : ChoiceWidth k≤B := (choice_width k) ▸ limit
  exact Nat.le_trans (direct_degree _) (degree_mono b
    (Nat.le_trans (choice_size tree out h) (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add v u) (Nat.mul_le_mul_left _ b)) _)) _)


/- 强制方向的谓词只引用真实盘、走法和长度，不再出现布线对象。 -/
def Forced {m : Nat} (u : Panel m) (b : Bool) (value : Nat) :=
  let A := u.board (zeros _)
  Exact u.rule A (u.base+2*value) ∧
  (∀ i, ∃ w, u.rule.valid A w ∧ Starts w i ∧ w.length=u.base+2*m) ∧
  (∀ w, Optimal u.rule A w → OnlySide u.blank w b) ∧
  (∀ i, Via u.blank A i ↔ i=b) ∧ (∀ i, Must u.blank A i ↔ i=b)

theorem force (tree : Questions (Fin a) Empty k) (out : Bits k → Bool) :
    let u := direct (choiceForm tree out)
    Complete u ∧ Forced u (out (honest (npTree tree))) (bestCost tree) := by
  let u := direct (choiceForm tree out)
  let A := u.board (zeros _)
  let b := out (honest (npTree tree))
  have h : Oriented u (Directed (choiceForm tree out)) Prod.fst := (direct_ok _).2
  have feas : Feasible (Directed (choiceForm tree out)) :=
    ⟨_,_,choice_backup tree out false⟩
  have cost : Exact u.rule A (u.base+2*bestCost tree) :=
    ((h.complete.standard h.valid).exact feas (zeros _) _).mpr (choice_nearest tree out)
  have all (w : List (Physical.Pos u.side)) (opt : Optimal u.rule A w) :
      OnlySide u.blank w b := by
    obtain ⟨q,⟨j,x⟩,⟨v,_⟩,e,side⟩ := h.decode feas (zeros _) w opt
    have len : w.length=u.base+2*bestCost tree := (cost.optimal opt.1).mp opt
    have eq : j=b := (choice_lower tree out v).2 (by omega)
    exact eq ▸ side
  obtain ⟨w,ok,shortest⟩ := cost.value
  have opt := (cost.optimal ok).mpr shortest
  refine ⟨h.complete,cost,?_,all,?_,?_⟩
  · intro i
    obtain ⟨v,g,len,start⟩ := h.write (zeros _) _ _ (choice_backup tree out i)
    rw [cost_all] at len
    exact ⟨v,g,start,len⟩
  · intro i
    constructor
    · rintro ⟨v,g,k⟩
      exact k.unique (all v g).starts
    rintro rfl
    exact ⟨w,opt,(all w opt).starts⟩
  intro i
  constructor
  · intro g
    exact (g.2 w opt).unique (all w opt).starts
  rintro rfl
  exact ⟨⟨w,ok⟩,fun v g => (all v g).starts⟩


theorem bit (tree : Questions (Fin a) Empty k) (out : Bits k → Bool)
    (h : TreeBound t tree) (limit : 2^k≤B) :
    let u := direct (choiceForm tree out)
    let A := u.board (zeros _)
    let correct := out (honest (npTree tree))
    Corner u.blank ∧ A u.blank = u.blank ∧
    u.side ≤ degreeFive B (HistSize k a) (choiceBoundSize B k t) ∧
    (∀ v, MD (emb (A v)) (emb v) ≤ 2) ∧
    u.base+2*ChoiceWidth k ≤ 2*(u.side*u.side) ∧
    bestCost tree < ChoiceWidth k ∧ Forced u correct (bestCost tree) := by
  obtain ⟨ok,result⟩ := force tree out
  exact ⟨Panel.corner _,closedHole (ok.reaches _),sizeLimit tree out h limit,
    ok.small.2 _,ok.small.1,Nat.lt_succ_of_le (Nat.sub_le _ _),result⟩

/- 共同首步的归约中，所有补全均有一条长度恰为公共阈值的最优解。 -/
theorem shared (f : Statement m (Fin r)) :
    let u := direct (commonForm f)
    let P := u.board (zeros _)
    let Q := u.board (ones _)
    Corner u.blank ∧ u.side ≤ degreeFive (m+1) r (f.size+12) ∧
    u.base+2*(m+1) ≤ 2*(u.side*u.side) ∧
    Number (Filled P Q) (2^(m+1)) ∧ Number (fun v => P v≠Q v) (3*(m+1)) ∧
    (∀ A, Filled P Q A → A u.blank=u.blank ∧ Exact u.rule A u.base ∧
      ∀ v, MD (emb (A v)) (emb v) ≤ 2) ∧
    (∀ i, Common u.blank (Filled P Q) i ↔ i=true ∧ ∀ x, ∃ y, Holds f x y) ∧
    ((∃ i, Common u.blank (Filled P Q) i) ↔ ∀ x, ∃ y, Holds f x y) := by
  let u := direct (commonForm f)
  have h : Oriented u (Directed (commonForm f)) Prod.fst := (direct_ok _).2
  have bound := direct_degree (commonForm f)
  rw [common_size] at bound
  have total : ∀ z, ∃ y, Directed (commonForm f) z y := fun z => ⟨_,common_default f z⟩
  have eq (i : Bool) := (h.common total i).trans (common_assignment f i)
  refine ⟨u.corner,bound,h.complete.small.1,h.complete.cube.countAll,h.complete.endpoints.1,
    ?_,eq,fun ⟨i,c⟩ => ((eq i).mp c).2,fun all => ⟨true,(eq _).mpr ⟨rfl,all⟩⟩⟩
  intro A good
  obtain ⟨hole,_,locality⟩ := h.complete.endpoints.2 A good
  exact ⟨hole,h.equal_length total good,locality⟩

#print axioms direct_degree
#print axioms sizeLimit
#print axioms force
#print axioms bit
#print axioms shared

end Grid.Compass
