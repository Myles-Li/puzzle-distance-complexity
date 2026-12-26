-- 删去公式末子句的出端后出现第三片叶子，故剩余图不可能有 Hamilton 路。
import LoopPivot
namespace LoopLock.Compare
open LoopLock.Network LoopLock.Network.Pin LoopLock.Sparse
open LoopLock.SAT (Node Raw Three RawSat)
open LoopLock.SAT.Node

theorem line_after_drop {α : Type} [DecidableEq α] {xs : List α} {edge : α → α → Bool}
    {S : α → Prop} (enum : Enumeration S xs)
    (sym : ∀ x y, edge x y=true → edge y x=true)
    {r : α} (hr : S r) {vs pi : List Int}
    (sub : ∀ i, i ∈ vs ↔ i ∈ nodes xs ∧ i≠code xs r)
    (ord : Order vs pi) (p : path (edges xs edge) pi) :
    Line (fun x => S x ∧ x≠r) (fun x y => edge x y=true)
      (fun x => code pi (code xs x)) (pi.length : Int) := by
  have m : ∀ x, S x ∧ x≠r → code xs x ∈ pi := by
    intro x h
    have t := (enum.mem x).mpr h.1
    exact (ord.members _).mpr ((sub _).mpr ⟨List.mem_map.mpr ⟨x,t,rfl⟩,
      fun e => h.2 (code_inj t ((enum.mem r).mpr hr) e)⟩)
  constructor
  · intro x hx
    have t := index_lt (m x hx)
    rw [code]
    omega
  · intro x y hx hy h
    exact code_inj ((enum.mem _).mpr hx.1) ((enum.mem _).mpr hy.1)
      (code_inj (m x hx) (m y hy) h)
  · intro i lo hi
    have n := Int.toNat_of_nonneg lo
    obtain ⟨j,e⟩ := some_at (xs:=pi) (i:=i.toNat) (by omega)
    obtain ⟨mem,b⟩ := index_at (distinct_uniq ord.diff) e
    obtain ⟨q,ne⟩ := (sub _).mp ((ord.members j).mp mem)
    obtain ⟨x,hx,z⟩ := List.mem_map.mp q
    subst j
    refine ⟨x,⟨(enum.mem x).mp hx,fun t => ne (congrArg (code xs) t)⟩,?_⟩
    rw [code,b,n]
  · intro x y hx hy t
    exact of_edge sym ((enum.mem _).mpr hx.1) ((enum.mem _).mpr hy.1)
      (near_adj p (m x hx) (m y hy) t)

theorem three_leaves {α : Type} [DecidableEq α] {S : α → Prop}
    {arc : α → α → Bool} {s t c : α} {full : List α}
    (e : Enumeration S full) (g : DNet S arc s t) (hc : S c) (ne : t≠c)
    {vs : List Int} (sub : ∀ i, i ∈ vs ↔ i ∈ nodes (expand full) ∧ i≠code (expand full) (O c)) :
    ¬ Hamiltonian vs (compiled full arc) := by
  rintro ⟨pi,ord,h⟩
  have L := line_after_drop e.expandEnum (wire_sym arc) (r:=O c) hc sub ord h
  obtain ⟨a,b,ha,hb,z,na,nb⟩ := L.two (s:=I s) (t:=O t) (x:=M c)
    ⟨g.source,by simp⟩ ⟨g.sink,by simp [ne]⟩
    (fun i j hi hj => g.leafI i j hi.1 hj.1)
    (fun i j hi hj => g.leafO i j hi.1 hj.1)
    (by simp) ⟨hc,by simp⟩ (by simp) (by simp)
  have ea := (wire_M (L.adj (M c) _ ⟨hc,by simp⟩ ha na)).resolve_right ha.2
  have eb := (wire_M (L.adj (M c) _ ⟨hc,by simp⟩ hb nb)).resolve_right hb.2
  exact z (ea.trans eb.symm)

def finalClause (cs : Raw) := C (2*cs.length)
def cIn (cs : Raw) := code (expand (sequence cs)) (I (finalClause cs))
def cMid (cs : Raw) := code (expand (sequence cs)) (M (finalClause cs))
def cOut (cs : Raw) := code (expand (sequence cs)) (O (finalClause cs))

def mainPath (cs : Raw) :=
  labels (sequence cs) (ordered (protect cs) (defaultX cs) (defaultW cs))
def restSeq (cs : Raw) := mainPath cs ++ [cIn cs,cMid cs]
def single (cs : Raw) : Batch := ⟨labelsV cs,graphE cs,[cOut cs],restSeq cs⟩

theorem full_seq (cs : Raw) : labelsV cs=mainPath cs ++ [cIn cs,cMid cs,cOut cs] := by
  change labels (sequence cs) (ordered (protect cs) (defaultX cs) (defaultW cs) ++
    [finalClause cs])=_
  rw [labels_cat]
  rfl

theorem full_rest (cs : Raw) : labelsV cs=restSeq cs ++ [cOut cs] := by
  rw [full_seq,restSeq,List.append_assoc]
  rfl

theorem single_ok {cs : Raw} (h : Three cs) : Valid (single cs) := by
  have d := (graph_ok h).points
  rw [full_rest] at d
  have r := distinct_cat.mp d
  refine ⟨graph_ok h,r.2.1,r.1,?_,?_⟩
  · dsimp only [single]; rw [full_rest]
    exact fun i m => mem_cat.mpr (Or.inr m)
  · intro i; dsimp only [single]; rw [full_rest,mem_cat]
    exact ⟨fun m => ⟨Or.inl m,r.2.2 i m⟩,fun m => m.1.resolve_right m.2⟩

theorem two_rest {cs : Raw} (h : Three cs) :
    2≤pc (restSeq cs) (graphE cs) := by
  have d := (single_ok h).restDiff
  have e : ¬Hamiltonian (restSeq cs) (graphE cs) := by
    apply three_leaves (enumeration cs) (network (protect cs)) (c:=finalClause cs)
    · simp [live,finalClause,protect]
    · simp [lastK,finalClause]
    · intro i
      have t := (single_ok h).mem i
      simpa [single,cOut,labelsV] using t
  have nz : 0<(restSeq cs).length := by simp [restSeq]
  have ne := mt (pc_hamilton d nz (es:=graphE cs)).mp e
  obtain ⟨pi,ord,r⟩ := pc_order d (graphE cs)
  have t := pieces_pos (pi:=pi) (by rw [ord.len d]; exact nz) (graphE cs)
  change pieces _ _=pc (restSeq cs) _ at r
  change pc (restSeq cs) _≠1 at ne
  omega

#print axioms three_leaves
#print axioms two_rest
end LoopLock.Compare
