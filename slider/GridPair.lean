-- SPDX-License-Identifier: MIT
import GridKnown

/-!
同一个未知最优长度的下界。自由位与询问费用解耦，给原回答加一位选择。
原回答真时两盘的所有最短解都横向。原回答假时两盘各有相反的唯一最优方向。
-/
namespace Grid.Duo
open Physical PuzzleLogic SwitchCost PuzzleLogic.Form
variable {q a : Nat}

abbrev Poll (q a : Nat) := Census.Source 0 q a
abbrev Line (q a : Nat) := PuzzleLogic.Raw (1+q) (1+a)

def signal (q a : Nat) : Line q a := some (.inl (leftIdx q 0))
def recorded (q a : Nat) : Line q a := some (.inr (leftIdx a 0))

def wire (q a : Nat) : PuzzleLogic.Raw (0+q) a → Line q a
  | none => recorded q a
  | some (.inr j) => some (.inr (rightIdx 1 j))
  | some (.inl j) =>
    match (chunk 0 q).lookup j with
    | .inl k => Fin.elim0 k
    | .inr k => some (.inl (rightIdx 1 k))

def ballot (q a : Nat) (f : Poll q a) : Form (Line q a) :=
  yes (f.rename (wire q a)) (equal (atom none)
    (yes (atom (signal q a)) (neg (atom (recorded q a)))))

theorem ballot_size (f : Poll q a) : (ballot q a f).size=f.size+8 := by
  simp only [ballot,yes,neg,equal,Form.size,rename_size]

theorem ballot_eval (f : Poll q a) (b z j : Bool) (u : Bits q) (y : Bits a) :
    Directed (ballot q a f) (cat (bit b) u) (z,cat (bit j) y) ↔
    Census.check (m:=0) (q:=q) f (zeros 0) u j y ∧ z=(b && !j) := by
  let e := rawInput z (cat (bit b) u) (cat (bit j) y)
  have route : (fun t => e (wire q a t))=rawInput j (cat (zeros 0) u) y := by
    funext t
    rcases t with _|⟨t|t⟩
    · simp only [wire,recorded,e,rawInput,Logic.put,rightVal,catL,bit]
    · rcases parts 0 q t with ⟨k,_⟩|⟨k,rfl⟩
      · exact Fin.elim0 k
      simp only [wire,chunkR,e,rawInput,Logic.put,leftVal,catR]
    simp only [wire,e,rawInput,Logic.put,rightVal,catR]
  have tag : e (recorded q a)=j := congrFun route none
  have first : e (signal q a)=b := by
    simp only [e,signal,rawInput,Logic.put,leftVal,catL,bit]
  have atRoot : e none=z := rfl
  change eval e (ballot q a f)=true ↔ _
  simp only [ballot,eval_yes,eval_equal,eval_neg,eval_atom,first,atRoot,tag,
    rename_eval,route,Census.check,Directed,beq_iff_eq,Bool.and_eq_true]

theorem split_one (w : Bits (1+q)) : ∃ b, ∃ u : Bits q, w=cat (bit b) u := by
  let t := Census.splitAux q w
  exact ⟨t.1,t.2,(Census.split_aux q w).symm⟩

def Accepts (f : Poll q a) (u : Bits q) (j : Bool) (y : Bits a) :=
  Census.check (m:=0) (q:=q) f (zeros 0) u j y

def Opinion (f : Poll q a) (P : Bits 0 → Prop) :=
  Census.Decides (Census.check (m:=0) (q:=q) f) P

variable {f : Poll q a} {P : Bits 0 → Prop}

theorem feasible (h : Opinion f P) : Feasible (Directed (ballot q a f)) := by
  obtain ⟨u,b,y,ok⟩ := h.live (zeros 0)
  exact ⟨_,_,(ballot_eval _ false _ _ _ _).mpr ⟨ok,rfl⟩⟩

#print axioms ballot_size
#print axioms ballot_eval
#print axioms split_one
#print axioms feasible

/-- 两种前缀的完整最近点分类，无需猜测真实回答。 -/
theorem minima (h : Opinion f P) :
    ∃ (k : Nat) (j : Bool), k≤q ∧ (j=true ↔ P (zeros 0)) ∧
    ∀ b v t, BestSide (Directed (ballot q a f)) (cat (bit b) (zeros q)) v t →
      distance (cat (bit b) (zeros q)) v=k ∧ t.1=(b && !j) := by
  obtain ⟨u,j,y,yes⟩ := h.live (zeros 0)
  obtain ⟨k,⟨u₀,j₀,y₀,ok,price⟩,small⟩ := leastBounded
    (H:=fun k => ∃ u i y, Accepts f u i y ∧ Census.cost u=k) _ ⟨u,j,y,yes,rfl⟩
  have least (v i t) (g : Accepts f v i t) : k ≤ Census.cost v :=
    small _ ⟨v,i,t,g,rfl⟩
  have value : j₀=true ↔ P (zeros 0) :=
    h.right _ _ _ _ ok (fun v i t g => price.symm ▸ least v i t g)
  refine ⟨k,j₀,price ▸ ham_upper _ _,value,?_⟩
  rintro b v ⟨z,w⟩ bestV
  obtain ⟨s,x,rfl⟩ := split_one v
  obtain ⟨i,t,rfl⟩ := split_one w
  obtain ⟨valid,out⟩ := (ballot_eval _ _ _ _ _ _).mp bestV.1
  have reserve := (ballot_eval f b _ _ _ _).mpr ⟨ok,rfl⟩
  have upper := bestV.2 _ _ reserve
  rw [distance_cat,distance_cat,ham_refl,Nat.zero_add] at upper
  change distance (bit b) (bit s) + Census.cost x ≤ Census.cost u₀ at upper
  have lower := least _ _ _ valid
  have eq := ham_zero.mp (show distance (bit b) (bit s)=0 by omega)
  have same : b=s := congrFun eq 0
  subst s
  have token : i=true ↔ P (zeros 0) :=
    h.right _ _ _ _ valid (fun v d r g => Nat.le_trans (by omega : Census.cost x≤k) (least v d r g))
  have bitEq := bool_value i j₀ (token.trans value.symm)
  refine ⟨?_,?_⟩
  · rw [distance_cat,ham_refl,Nat.zero_add]
    change Census.cost x=k
    omega
  change z=(b && !j₀)
  rw [out,bitEq]

#print axioms minima


variable {d : Panel (1+q)}

theorem pair_cases (h : Opinion f P) (g : Oriented d (Directed (ballot q a f)) Prod.fst) :
    ∃ (k : Nat) (j : Bool), k≤q ∧ (j=true ↔ P (zeros 0)) ∧
      ∀ b, let A := Face.entry d (zeros q) (bit b)
           Exact d.rule A (d.base+2*k) ∧ Must d.blank A (b && !j) := by
  obtain ⟨k,j,bound,truth,all⟩ := minima h
  have live := feasible h
  refine ⟨k,j,bound,truth,?_⟩
  intro b
  obtain ⟨v,t,best⟩ := Census.exists_best live (cat (bit b) (zeros q))
  constructor
  · have fee := (all b v t best).1
    have e := ((g.complete.standard g.valid).exact live (cat (bit b) (zeros q))
      (distance (cat (bit b) (zeros q)) v)).mpr ⟨⟨v,t,best.1,rfl⟩,best.2⟩
    rw [fee] at e
    exact e
  exact (g.must live _ _).mpr (fun s w ok => (all b s w ok).2)

def Flat (o : Offer) :=
  ∃ L, L ≤ 2*(o.n*o.n) ∧ ∀ A, o.fill A → Exact o.rule A L

theorem collision {n : Nat} {β : Pos n} {A : Board n} {i j : Bool}
    (v : Via β A i) (m : Must β A j) : i=j := by
  obtain ⟨w,b,s⟩ := v
  exact s.unique (m.2 w b)

theorem two (h : Opinion f P) (g : Oriented d (Directed (ballot q a f)) Prod.fst) :
    let o := Face.mask d (zeros q)
    Flat o ∧ Unanimous o.blank o.fill ∧
      ∀ i, Common o.blank o.fill i ↔ i=false ∧ P (zeros 0) := by
  obtain ⟨k,j,bound,truth,all⟩ := pair_cases h g
  have cube := Face.cube g.complete (zeros q)
  have both (A) (fill : (Face.mask d (zeros q)).fill A) : ∃ b, Face.entry d (zeros q) (bit b) = A := by
    obtain ⟨w,rfl⟩ := cube.onto A fill
    have e : bit (w 0)=w := by
      funext l
      rw [show l=0 by exact Fin.ext (by omega)]
      rfl
    exact ⟨_,congrArg (Face.entry d (zeros q)) e⟩
  refine ⟨⟨d.base+2*k,?_,?_⟩,?_,?_⟩
  · change d.base+2*k≤2*(d.side*d.side)
    have := g.complete.small.1
    omega
  · intro A fill
    obtain ⟨b,rfl⟩ := both A fill
    exact (all b).1
  · intro A fill _
    obtain ⟨b,rfl⟩ := both A fill
    exact ⟨_,(all b).2⟩
  intro i
  constructor
  · intro cls
    have expected (b : Bool) : i=(b && !j) :=
      collision (cls _ (cube.ok (bit b)) (all b).2.1) (all b).2
    have zero := expected false
    have one := expected true
    have eq : j=true := by
      cases z : j <;> simp [z] at zero one ⊢
      exact False.elim (Bool.false_ne_true (zero.symm.trans one))
    exact ⟨zero,truth.mp eq⟩
  rintro ⟨rfl,ok⟩ A fill _
  obtain ⟨b,rfl⟩ := both A fill
  have must := (all b).2
  rw [truth.mpr ok] at must
  obtain ⟨w,v,e⟩ := (all b).1.value
  have opt := ((all b).1.optimal v).mpr e
  refine ⟨w,opt,?_⟩
  simpa using must.2 _ opt

#print axioms pair_cases
#print axioms two


def twins (t : Census.ListOf 0 q a) (out : Census.Process 0 q) :=
  Face.mask (Grid.direct (ballot q _ (Census.combined t (Census.post 0 q out)))) (zeros q)

/-- 两盘均可达，均只有一个最优首步，长度相等。唯一自由位对应三枚标签。
读取时无需把共同最短长度当作输入。这里兼容空询问表和空见证。 -/
theorem hidden_lower (t : Census.ListOf 0 q a) (out : Census.Process 0 q) :
    let o := twins t out
    let ok := Census.accepts t out (zeros 0)
    o.Legal 1 ∧ Flat o ∧ Unanimous o.blank o.fill ∧
      (∀ i, (Common o.blank o.fill i ↔ i=false ∧ ok) ∧
        (CommonMust o.blank o.fill i ↔ i=false ∧ ok)) ∧
      ((∃ i, Common o.blank o.fill i) ↔ ok) ∧
      ((∃ i, CommonMust o.blank o.fill i) ↔ ok) := by
  let body := Census.combined t (Census.post 0 q out)
  have g := (direct_ok (ballot q _ body)).2
  have h := Census.computed t (Census.post 0 q out) (Census.determined _)
  rw [Census.semantics] at h
  obtain ⟨flat,one,both⟩ := two h g
  have forced (i : Bool) := (same_test (Sync.all_caps _).1 one i).symm.trans (both i)
  refine ⟨Face.legal g.complete _,flat,one,fun i => ⟨both i,forced i⟩,?_,?_⟩
  · exact ⟨fun ⟨i,c⟩ => ((both i).mp c).2,fun e => ⟨false,(both _).mpr ⟨rfl,e⟩⟩⟩
  exact ⟨fun ⟨i,c⟩ => ((forced i).mp c).2,fun e => ⟨false,(forced _).mpr ⟨rfl,e⟩⟩⟩

theorem twins_bound (t : Census.ListOf 0 q a) (out : Census.Process 0 q)
    (k : Nat) (bound : ∀ i, (t i).size ≤ k) :
    (twins t out).n ≤ degreeFive (1+q) (1+a*q+2*out.wireCount)
      (q*(k+3)+2*(out.treeCost+3*out.wireCount)+19) := by
  let b := Census.combined t (Census.post 0 q out)
  have aux : 1+Census.Slots q a (Census.Extra out) ≤ 1+a*q+2*out.wireCount := by
    dsimp only [Census.Slots,Census.Extra]
    rw [(Census.opposite_cost out).1]
    omega
  apply Census.direct_bounded (ballot q _ b) _ _ aux
  rw [ballot_size]
  have sz := Census.length t (Census.post 0 q out) k bound
  rw [Census.post_size] at sz
  dsimp only [b]
  omega

#print axioms collision
#print axioms twins
#print axioms hidden_lower
#print axioms twins_bound

end Grid.Duo
