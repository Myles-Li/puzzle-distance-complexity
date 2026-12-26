-- SPDX-License-Identifier: MIT
-- 固定边与逐位可选边并无重复。通过无向邻域的包含关系从原图继承度数四的界。
import LoopQAdj
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three)
open SAT.Node Network.Pin
variable {q : Nat} (cs : Raw)


theorem decode_neighbor {p : Pin Node} {v : Int} {E : Node → Node → Bool}
    (hp : p∈team cs q) (h : adjacent (compiled (whole cs q) E) (number cs q p) v) :
    ∃ y, y∈team cs q ∧ number cs q y=v ∧ wire E p y=true := by
  obtain ⟨x,y,hx,hy,e,d,a⟩ := indirect cs h
  have t := code_inj hx hp e
  subst x
  exact ⟨y,hy,d,a⟩

theorem core_only (i : Fin q) (v : Int) :
    adjacent (coreEdges cs q) (pin cs i) v ↔ v=stem cs i := by
  constructor
  · intro h
    obtain ⟨y,_,d,a⟩ := decode_neighbor cs (E:=off cs q) (pin_live cs i) h
    rcases wire_O a with rfl|⟨u,_,h⟩
    · exact d.symm
    simp [off,cut,permit,owner_key] at h
  rintro rfl
  exact direct cs (E:=off cs q) (pin_live cs i) (stem_live cs i) (by simp [wire])

theorem core_pin (i : Fin q) : degree (coreEdges cs q) (pin cs i)=1 := by
  have d : distinct [stem cs i] := by simp [distinct]
  have c : Order [stem cs i] (incident (pin cs i) (coreEdges cs q)) :=
    ⟨incident_diff _ (prune_simple _),fun v => by
      rw [incident_iff,core_only]; simp⟩
  rw [incident_size,c.len d]
  rfl

theorem core_ne_link (i : Fin q) (b : Bool) :
    ¬ adjacent (coreEdges cs q) (pin cs i) (dest cs i b) := by
  intro h
  cases code_inj (dest_live cs i b) (stem_live cs i) ((core_only cs i _).mp h)

theorem nr_cat {s t : List Slot} (a : noRepeat s) (b : noRepeat t)
    (apart : ∀ e, e∈t → ¬adjacent s e.1 e.2) : noRepeat (s++t) := by
  induction s with
  | nil => exact b
  | cons x s ih =>
    refine ⟨?_,ih a.2 ?_⟩
    · intro h
      rcases cat_adj.mp h with h|h
      · exact a.1 h
      rcases h with h|h
      · exact apart _ h (.inl (List.mem_cons_self _ _))
      exact apart _ h (.inr (List.mem_cons_self _ _))
    intro e m k
    exact apart _ m (Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _) k)

theorem links_clean (b : Fin q → Bool) {is : List (Fin q)} (d : uniq is) :
    noRepeat (is.map ((net cs q).link b)) := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_,ih d.2⟩
    rintro (a|a)
    · obtain ⟨j,m,e⟩ := List.mem_map.mp a
      have t := pin_inj cs j i (congrArg Prod.fst e)
      exact d.1 (t ▸ m)
    obtain ⟨j,_,e⟩ := List.mem_map.mp a
    exact pin_dest cs j i (b i) (congrArg Prod.fst e)

theorem simple (b : Fin q → Bool) : noRepeat ((net cs q).edges b) := by
  refine nr_cat (s:=coreEdges cs q) (t:=chosenLinks cs b) (prune_simple _)
    (links_clean cs b (ids_clean q)) ?_
  intro e m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact core_ne_link cs i (b i)

theorem original_adj (b : Fin q → Bool) {u v : Int}
    (h : adjacent ((net cs q).edges b) u v) :
    adjacent (graphE (padded cs q)) u v := by
  obtain ⟨x,y,m,n,rfl,rfl,e⟩ :=
    indirect cs (E:=cut cs true b) ((adjacent_same cs b _ _).mp h)
  apply direct cs (E:=arc (form cs q)) m n
  cases x <;> cases y <;> first | exact e | exact cut_sub cs e

theorem graphs {cs : Raw} (h : Three cs) (b : Fin q → Bool) :
    Graph (net cs q).vs ((net cs q).edges b) 4 := by
  have g := graph_ok (pad_three cs q h)
  have ord := whole_order cs q
  refine ⟨g.cap_ge,ord.diff,?_,simple cs b,?_⟩
  · intro s m
    have u := original_adj cs b (u:=s.1) (v:=s.2) (.inl m)
    have t : s.1∈pool cs q ∧ s.2∈pool cs q ∧ s.1≠s.2 := by
      rcases u with a|a
      · exact g.endpoints _ a
      have w := g.endpoints _ a
      exact ⟨w.2.1,w.1,Ne.symm w.2.2⟩
    exact ⟨(ord.members _).mpr t.1,(ord.members _).mpr t.2.1,t.2.2⟩
  intro v m
  have c := g.degree_bound v ((ord.members v).mp m)
  have le := subset_size (ys:=incident v (graphE (padded cs q)))
    (incident_diff v (simple cs b))
    (fun _ z => (incident_iff _ _ _).mpr (original_adj cs b ((incident_iff _ _ _).mp z)))
  rw [incident_size] at c ⊢
  omega

end LoopLock.Quant
#print axioms LoopLock.Quant.core_pin
#print axioms LoopLock.Quant.graphs

