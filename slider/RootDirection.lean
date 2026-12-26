-- SPDX-License-Identifier: MIT
import RootResult

/-!
一般首尾与真子路接口。比较最短方向时，上界只需为每个实际选树提供一条足够短的路。
真子路承诺不要求最优，给定参考路从同一侧出入即可。
-/
namespace Physical
open TileCharge
variable {k : Nat} {β p : Pos k} {B A : Board k} {qs : List (Pos k)}
variable {d : RootPlan} {i : Bool} {vs : List Nat}

def BothEnds (β : Pos k) (qs : List (Pos k)) (i : Bool) :=
  ∃ q head tail, emb q = sideStep i ∧ qs = q::head ∧ (β::qs).reverse = β::q::tail

def ProperGeodesics (β : Pos k) (B : Board k) (qs : List (Pos k)) :=
  ∀ (x y : Pos k) (C D : Board k) (pre mid post : List (Pos k)),
    qs = (pre ++ mid) ++ post → Walk β B β pre C x → Walk β C x mid D y →
    Walk β D y post id β → mid.length < qs.length →
    ∀ other : List (Pos k), Walk β C x other D y → mid.length ≤ other.length

def ShortestClosed (β : Pos k) (B : Board k) (qs : List (Pos k)) :=
  Walk β B β qs id β ∧ ∀ path, Walk β B β path id β → qs.length ≤ path.length

def TreeUpper (d : RootPlan) (β : Pos k) (B : Board k) :=
  ∀ i vs, Junction.Tree d.g (d.remaining i) vs →
    ∃ path, Walk β B β path id β ∧ path.length ≤ d.cost i vs

theorem charged_flags (d : RootPlan) (vs : List Nat) (ms : List Mark) :
    d.sw.distance vs ms ≤ flaggedCount d.sw.active ms := by
  unfold Switches.distance
  induction ms with
  | nil => simp [flaggedCount]
  | cons m ms ih =>
    rw [flaggedCount,flaggedCount]
    refine Nat.add_le_add ?_ ih
    cases h : d.sw.active m <;> simp [Switches.miss,h]
    split <;> omega

theorem RootStatic.within (st : RootStatic d β B)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (i : Bool) (vs : List Nat) :
    d.cost i vs ≤ d.limit := by
  have dist := charged_flags d vs d.body
  have ok := st.bias
  unfold RootPlan.cost RootPlan.limit RootPlan.depth RootPlan.tip RootPlan.allowance RootPlan.scale
  split <;> omega

theorem corner_step (home : emb β = corner0) (e : Adj (emb β) (emb p))
    (avoid : emb p ≠ sideStep (!i)) : emb p = sideStep i := by
  rw [home] at e
  cases i <;> simp [Adj,corner0,sideStep,coord,emb] at e avoid ⊢ <;> omega

theorem Walk.begin_side (h : Walk β A β qs B β) (home : emb β = corner0)
    (pos : 0 < qs.length) (avoid : sideStep (!i) ∉ (β::qs).map emb) :
    ∃ q tail, emb q = sideStep i ∧ qs = q::tail := by
  cases h with
  | stop => simp at pos
  | @step _ _ _ q _ rest _ e _ =>
    exact ⟨q,rest,corner_step home e (fun eq => avoid (List.mem_map.mpr ⟨q,by simp,eq⟩)),rfl⟩

theorem Walk.both_ends (h : Walk β B β qs id β) (home : emb β = corner0)
    (pos : 0 < qs.length) (avoid : sideStep (!i) ∉ (β::qs).map emb) : BothEnds β qs i := by
  obtain ⟨q,head,hq,first⟩ := h.begin_side home pos avoid
  obtain ⟨rs,rev,trace,_⟩ := h.reverse
  have eq := congrArg List.length trace
  simp only [List.length_cons,List.length_reverse] at eq
  have back : sideStep (!i) ∉ (β::rs).map emb := by rw [trace,← List.reverse_map,mem_rev]; exact avoid
  obtain ⟨p,tail,hp,last⟩ := rev.begin_side home (by omega) back
  have same : p = q := emb_inj (hp.trans hq.symm)
  subst p
  exact ⟨q,head,tail,hq,first,by rw [← trace,last]⟩

theorem RootPlan.cost_pos (d : RootPlan) (i : Bool) (vs : List Nat) : 0 < d.cost i vs := by
  rw [RootPlan.expanded]
  omega

theorem ShortestClosed.direction (h : ShortestClosed β B qs) (st : RootStatic d β B)
    (size : flaggedCount d.sw.active d.body ≤ d.M) (upper : TreeUpper d β B)
    (existsTree : ∃ i vs, Junction.Tree d.g (d.remaining i) vs) :
    ∃ i vs, Junction.Tree d.g (d.remaining i) vs ∧ vs.length = d.t ∧
      d.cost i vs = qs.length ∧ BothEnds β qs i ∧
      sideStep (!i) ∉ (β::qs).map emb ∧
      ∀ j ws, Junction.Tree d.g (d.remaining j) ws → d.cost i vs ≤ d.cost j ws := by
  have all : ∀ j ws, Junction.Tree d.g (d.remaining j) ws → qs.length ≤ d.cost j ws := by
    intro j ws tree
    obtain ⟨path,valid,len⟩ := upper j ws tree
    exact Nat.le_trans (h.2 path valid) len
  obtain ⟨j,ws,tr⟩ := existsTree
  have budget := Nat.le_trans (all j ws tr) (st.within size j ws)
  obtain ⟨i,vs,tree,count,lower,avoid⟩ := h.1.root_lower st budget
  have eq := Nat.le_antisymm lower (all i vs tree)
  have pos := Nat.lt_of_lt_of_le (d.cost_pos i vs) lower
  exact ⟨i,vs,tree,count,eq,h.1.both_ends st.home pos (avoid eq),avoid eq,
    fun l ys hy => Nat.le_trans lower (all l ys hy)⟩

theorem BothEnds.proper (ends : BothEnds β qs i)
    (avoid : ∀ alt, Walk β B β alt id β → alt.length < qs.length →
      sideStep i ∉ (β::alt).map emb) : ProperGeodesics β B qs := by
  obtain ⟨q,head,tail,eq,first,last⟩ := ends
  intro x y C D pre mid post split left center right short other new
  exact Walk.all_proper first last
    (fun alt path lt mem => avoid _ path lt (List.mem_map.mpr ⟨q,mem,eq⟩))
    split left center right short new

theorem Walk.coord_parity {r : Pos k} (h : Walk β A p qs B r) :
    (color (emb p) + (qs.length : Int)) % 2 = color (emb r) % 2 := by
  induction h with
  | stop => simp
  | step _ e _ ih =>
    simp only [List.length_cons]
    unfold color at ih ⊢
    unfold Adj at e
    omega

theorem Walk.all_even (h : Walk β B β qs id β) : qs.length % 2 = 0 := by
  have value := h.coord_parity
  omega


def RootPlan.reference (d : RootPlan) :=
  d.base + 2*(d.fixed+d.depth+1900*d.scale+1)

theorem RootPlan.reference_ok (d : RootPlan) : d.reference ≤ d.limit := by
  have := d.large
  unfold RootPlan.reference RootPlan.limit RootPlan.allowance RootPlan.depth
  omega

-- 偏置一单位时，任何短于参考长度的路恰好少两步，且只能取零分支。
-- 此处甚至允许额外的开关。这样的路必须顺带做到零错配。
theorem Walk.cheaper (h : Walk β B β qs id β) (st : RootStatic d β B)
    (bias : d.bias = 1) (short : qs.length < d.reference) :
    qs.length+2 = d.reference ∧ BothEnds β qs false ∧
    sideStep true ∉ (β::qs).map emb ∧
    ∃ vs, Junction.Tree d.g (d.remaining false) vs ∧ d.sw.distance vs d.body = 0 := by
  obtain ⟨i,vs,tr,_,lo,side⟩ := h.root_lower st (Nat.le_trans (Nat.le_of_lt short) d.reference_ok)
  have pos := Nat.lt_of_lt_of_le (d.cost_pos i vs) lo
  have even := h.all_even
  have branch : i = false := by
    cases i with
    | false => rfl
    | true =>
      simp [RootPlan.cost,RootPlan.tip,bias] at lo
      unfold RootPlan.reference at short
      omega
  subst i
  have exact_fee : d.cost false vs = qs.length ∧ qs.length+2 = d.reference ∧
      d.sw.distance vs d.body = 0 := by
    simp [RootPlan.reference,RootPlan.cost,RootPlan.tip,RootPlan.base] at lo short ⊢
    omega
  have never := side exact_fee.1
  exact ⟨exact_fee.2.1,h.both_ends st.home pos never,never,vs,tr,exact_fee.2.2⟩

theorem BothEnds.reference_proper (ends : BothEnds β qs true)
    (st : RootStatic d β B) (bias : d.bias = 1) (len : qs.length = d.reference) :
    ProperGeodesics β B qs := by
  apply ends.proper
  intro alt h shorter
  rw [len] at shorter
  exact (h.cheaper st bias shorter).2.2.1

theorem Walk.reference_optimal (h : Walk β B β qs id β) (st : RootStatic d β B)
    (bias : d.bias = 1) (len : qs.length = d.reference) (upper : TreeUpper d β B) :
    ShortestClosed β B qs ↔
      ¬ ∃ vs, Junction.Tree d.g (d.remaining false) vs ∧ d.sw.distance vs d.body = 0 := by
  constructor
  · rintro shortest ⟨vs,tree,no⟩
    obtain ⟨path,legal,cost⟩ := upper false vs tree
    have le := shortest.2 path legal
    simp [RootPlan.cost,RootPlan.tip,no] at cost
    unfold RootPlan.reference at len
    omega
  intro impossible
  refine ⟨h,?_⟩
  intro path legal
  by_cases shorter : path.length < d.reference
  · exact False.elim (impossible (legal.cheaper st bias shorter).2.2.2)
  omega

#print axioms ShortestClosed.direction
#print axioms Walk.cheaper
#print axioms BothEnds.reference_proper
#print axioms Walk.reference_optimal

end Physical
