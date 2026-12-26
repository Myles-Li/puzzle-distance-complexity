-- 以私有列正向单位步开局的最短解与最优图点序的指定首点对应。
import LoopTight
namespace LoopLock.Compare
open LoopLock.Sharp Step

theorem no_positive {a : Int → Int} (binaryA : binary a) (k : Nat) (c : Int) :
    V c true ∉ walk a zeroVec k := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,mem_cat]
    intro t
    have z := t.resolve_right ih
    rcases binaryA (k : Int) with h|h <;> simp [shift,h,zeroVec] at z

theorem outgoing_end {n u : Int} {ss : List Slot} (pos : 0<n) (sn : (ss.length : Int)≤n)
    (a : (u,u) ∈ ss) (leg : Legal n (outgoing n ss u)) :
    ∃ v, promote (privateCol ss u) false (outgoing n ss u)=v++[V (privateCol ss u) false] := by
  have j : vy n (privateCol ss u) (outgoing n ss u) ≠ 0 := by
    have e := walk_effect pos (vec_binary n ss u) binary_zero
      (vec_period _ _ _) (period_zero _) (privateCol ss u)
    rw [private_value sn a,if_pos rfl,zeroVec] at e
    unfold outgoing
    omega
  obtain ⟨d,v,e⟩ := promoted_last leg (private_valid sn a) j
  cases d with
  | false => exact ⟨v,e⟩
  | true =>
    have m : V (privateCol ss u) true ∈ promote (privateCol ss u) false (outgoing n ss u) := by
      rw [e]; exact mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
    exact False.elim (no_positive (vec_binary n ss u) _ _ (promote_sub m))

theorem optimal_charge {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap≤n)
    (opt : Optimal n (graphBoard n vs es cap) w) :
    (w.length : Int)=charge vs.length cap (pc vs es) := by
  obtain ⟨pi,o,p⟩ := pc_order g.points es
  have z := graph_solve g h o
  have t := z.2.2
  rw [p] at t
  have u := opt.2.2 _ z.1 z.2.1
  have l := graph_lower g h opt.1 opt.2.1
  omega

theorem private_exists {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap≤n)
    (a : (u,u) ∈ slots vs es cap) (f : GoodFirst vs es u) :
    starts n (graphBoard n vs es cap) (V (privateCol (slots vs es cap) u) true) := by
  obtain ⟨pi,o,p⟩ := f
  have ord := order_comp o (reverse_order o.diff)
  have cost := (pieces_flip es (u::pi)).trans p
  rw [List.reverse_cons] at ord cost
  obtain ⟨leg,done,len⟩ := graph_lift g h ord
  rw [cost] at len
  let ss := slots vs es cap
  let c := privateCol ss u
  let stem := routeStem n (graphRows vs cap) (graphOwn vs cap) (vec n ss) zeroVec (pi.reverse++[u])
  have e : graphWord n vs es cap (pi.reverse++[u])=stem++outgoing n ss u :=
    stem_eq n _ _ _ _ _ _
  rw [e] at leg done len
  have l := legal_parts leg
  obtain ⟨v,last⟩ := outgoing_end (side_size h).1 (columns_fit g h) a l.2
  let w := stem ++ promote c false (outgoing n ss u)
  have t : Legal n w := l.1.append (promote_legal l.2 _ _)
  have r : Reaches n (graphBoard n vs es cap) w := by
    intro x hx
    have d := done x hx
    dsimp only [w,outgoing]
    rw [run_append,promote_run (walk_vertical _ _ _),←run_append]
    exact d
  have size : (w.length : Int)=charge vs.length cap (pc vs es) := by
    rw [List.length_append] at len
    rw [show w=stem++promote c false (outgoing n ss u) from rfl,
      List.length_append,promote_size]
    exact len
  have opt : Optimal n (graphBoard n vs es cap) (undo w) := by
    refine ⟨t.undo_legal,r.solve,?_⟩
    intro y yl ys
    have lo := graph_lower g h yl ys
    rw [undo_len]; omega
  have starts : undo w=V c true::undo (stem++v) := by
    dsimp only [w,c]
    rw [last,←List.append_assoc,undo_append]
    rfl
  rw [starts] at opt
  exact ⟨_,opt⟩

theorem private_first {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap+1<n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap) :
    starts n (graphBoard n vs es cap) (V (privateCol (slots vs es cap) u) true)
    ↔ GoodFirst vs es u := by
  have le : side vs cap≤n := by omega
  constructor
  · rintro ⟨v,opt⟩
    exact leading_private g h m a opt.1 opt.2.1 (by rw [optimal_charge g le opt]; omega)
  · exact private_exists g le a

#print axioms private_first
end LoopLock.Compare
