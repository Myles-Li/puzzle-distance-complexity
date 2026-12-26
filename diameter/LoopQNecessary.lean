-- SPDX-License-Identifier: MIT
-- 原起终点的两个叶子不可删除。每个受控 O 均伴随不可删除的 M，它在路径内点必须走向 O。
import LoopQGraph
import LoopQPrice
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)


theorem line_of_path {pi : List Int} {es : List Slot} (d : distinct pi) (p : path es pi) :
    Line (fun v => v∈pi) (adjacent es) (code pi) (pi.length : Int) := by
  constructor
  · intro x m
    have t := index_lt m
    unfold code
    omega
  · exact fun _ _ a b => code_inj a b
  · intro i lo hi
    have n := Int.toNat_of_nonneg lo
    obtain ⟨j,e⟩ := some_at (xs:=pi) (i:=i.toNat) (by omega)
    obtain ⟨mem,b⟩ := index_at (distinct_uniq d) e
    exact ⟨j,mem,by rw [code,b,n]⟩
  exact fun _ _ a b => near_adj p a b

def source (q : Nat) := number cs q (I (K 0))
def sink (q : Nat) := number cs q (O (lastK (form cs q)))

theorem source_live (q : Nat) : I (K 0)∈team cs q :=
  ((team_ok cs q).mem _).mpr (network _).source
theorem sink_live (q : Nat) : O (lastK (form cs q))∈team cs q :=
  ((team_ok cs q).mem _).mpr (network _).sink

theorem source_mem (q : Nat) : source cs q∈plain cs q :=
  ordinary cs (source_live cs q) (by simp)

theorem sink_mem (q : Nat) : sink cs q∈plain cs q := by
  refine ordinary cs (sink_live cs q) ?_
  intro i e
  have u := key_bound cs i
  have v := Node.K.inj (Pin.O.inj e)
  omega

theorem source_sink (q : Nat) : source cs q≠sink cs q := by
  intro h
  cases code_inj (source_live cs q) (sink_live cs q) h

theorem large (q : Nat) : 2≤(net cs q).base.length := by
  have d : distinct [source cs q,sink cs q] := by simp [distinct,source_sink]
  apply subset_size (ys:=plain cs q) d
  intro v m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact source_mem cs q
  exact sink_mem cs q

theorem leaf_transfer (b : Fin q → Bool) (pi : List Int) {p : Pin Node} (m : p∈team cs q)
    (h : leaf (PinSet (live (form cs q))) (Wired (cut cs true b)) p) :
    leaf (fun v => v∈pi) (adjacent (wires cs b)) (number cs q p) := by
  intro a c _ _ ra rc
  obtain ⟨u,hu,rfl,e⟩ := decode_neighbor cs (E:=cut cs true b) m ra
  obtain ⟨v,hv,rfl,f⟩ := decode_neighbor cs (E:=cut cs true b) m rc
  exact congrArg (number cs q) (h u v (((team_ok cs q).mem _).mp hu)
    (((team_ok cs q).mem _).mp hv) e f)

theorem stem_only (b : Fin q → Bool) (i : Fin q) {v : Int}
    (h : adjacent (wires cs b) (stem cs i) v) :
    v=number cs q (I (K (key cs i))) ∨ v=pin cs i := by
  obtain ⟨p,_,rfl,e⟩ := decode_neighbor cs (E:=cut cs true b) (stem_live cs i) h
  rcases wire_M e with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

theorem force_pin (b : Fin q → Bool) {pi : List Int}
    (l : Line (fun v => v∈pi) (adjacent (wires cs b)) (code pi) (pi.length : Int))
    (base : ∀ v, v∈plain cs q → v∈pi) (i : Fin q) : pin cs i∈pi := by
  have hs := base _ (source_mem cs q)
  have ht := base _ (sink_mem cs q)
  have hm := base _ (stem_mem cs i)
  have ms : stem cs i≠source cs q := by
    intro e; cases code_inj (stem_live cs i) (source_live cs q) e
  have mt : stem cs i≠sink cs q := by
    intro e; cases code_inj (stem_live cs i) (sink_live cs q) e
  obtain ⟨a,d,ha,hd,ne,na,nd⟩ := l.two hs ht
    (leaf_transfer cs b pi (source_live cs q) (cut_net cs b).leafI)
    (leaf_transfer cs b pi (sink_live cs q) (cut_net cs b).leafO)
    (source_sink cs q) hm ms mt
  rcases stem_only cs b i (l.adj _ _ hm ha na) with ea|ea
  · rcases stem_only cs b i (l.adj _ _ hm hd nd) with ed|ed
    · exact False.elim (ne (ea.trans ed.symm))
    exact ed ▸ hd
  exact ea ▸ ha

theorem necessary (b : Fin q → Bool) (pi : List Int) (d : distinct pi)
    (sub : ∀ v, v∈pi → v∈(net cs q).vs)
    (base : ∀ v, v∈(net cs q).base → v∈pi)
    (p : path ((net cs q).edges b) pi) : Order (net cs q).vs pi := by
  refine ⟨d,fun v => ⟨sub v,?_⟩⟩
  intro m
  change v ∈ plain cs q ++ marked cs q at m
  rcases mem_cat.mp m with a|a
  · exact base _ a
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  exact force_pin cs b (line_of_path d ((path_same cs b pi).mp p)) base i

end LoopLock.Quant
#print axioms LoopLock.Quant.large
#print axioms LoopLock.Quant.necessary

