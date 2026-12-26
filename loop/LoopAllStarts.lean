-- 扫描全部最短字可行的首步。恰好是所有最优端点向量支持列的向下步。
import LoopCanonical
namespace LoopLock.Normal
open Step LoopLock.Sharp LoopLock.Compare
variable {n : Int} {x : Int → Int → Int} {rows : List Int} {w v : Word}
    {y : Int → Int}

theorem Canonical.last (ok : Canonical n rows x y w) :
    (scan rows w=[] ∧ Straight n y zeroVec w) ∨
    ∃ rs r u v, scan rows w=rs++[r] ∧ r ∈ rows ∧
      w=u++v ∧ Straight n (x r) zeroVec v := by
  induction ok with
  | finish a => exact Or.inl ⟨no_read a.1 _,a⟩
  | @follow v y r w m a _ ih =>
    rw [scan_join,no_read a.1,List.nil_append,scan,if_pos m]
    rcases ih with ⟨e,x⟩|⟨rs,i,u,l,e,h,z,b⟩
    · right
      refine ⟨[],r,v++[H r true],w,?_,m,?_,x⟩
      · rw [e]; rfl
      · rw [List.append_assoc]; rfl
    · right
      refine ⟨r::rs,i,v++(H r true::u),l,?_,h,?_,b⟩
      · rw [e]; rfl
      · rw [z,List.append_assoc,List.cons_append]

theorem Straight.ending {s : Step} (v : Straight n y zeroVec (w++[s]))
    (leg : Legal n (w++[s])) (bit : binary y) :
    ∃ c, 0≤c ∧ c<n ∧ s=V c false ∧ y c=1 := by
  have m : s ∈ w++[s] := mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
  cases s with
  | H i d => exact False.elim (v.1 _ _ m)
  | V c d =>
    have u := leg.col _ _ m
    obtain ⟨z,h⟩ := v.2 c u.1 u.2
    have p := vy_bound n c w
    refine ⟨c,u.1,u.2,?_⟩
    rcases bit c with b|b <;> cases d <;>
      simp [b,vy_append,vy,dy,unit,zeroVec,cost_append,cost,hit,norm] at z h ⊢ <;> omega

variable {vs : List Int} {es : List Slot} {cap : Nat}

theorem NormalWord.ending (a : NormalWord n vs es cap w) (pr : Private vs es cap)
    (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length) :
    ∃ u c t, 0≤c ∧ c<n ∧ w=t++[V c false] ∧
      GoodFirst vs es u ∧ vec n (slots vs es cap) u c=1 := by
  rcases a.route.last with ⟨empty,_⟩|⟨rs,r,t,v,scanEq,_,e,last⟩
  · have z := a.order.len g.points
    rw [orderOf,sequence,empty,List.map_nil,squash,List.length_nil] at z
    omega
  · let u := graphOwn vs cap r
    have eord : ∃ ys, orderOf vs cap w=ys++[u] := by
      rw [orderOf,sequence,scanEq,List.map_append,List.map_cons,List.map_nil]
      exact squash_tail _ _
    obtain ⟨ys,tail⟩ := eord
    have mem : u ∈ vs := (a.order.members _).mp (by
      rw [tail]; exact mem_cat.mpr (Or.inr (List.mem_cons_self _ _)))
    have nonempty : v≠[] := by
      intro none
      have sn := columns_fit g h
      have z := pr u mem
      have q := private_valid sn z
      have j := (last.2 _ q.1 q.2).1
      rw [none,vy,Int.add_zero,graphBits,private_value sn z,if_pos (show graphOwn vs cap r=u from rfl)] at j
      simp [zeroVec] at j
    obtain ⟨rest,s,eq⟩ := exists_tail v nonempty
    subst v
    have z := a.legal
    rw [e] at z
    obtain ⟨c,l,b,id,hit⟩ := last.ending (legal_parts z).2 (vec_binary _ _ _)
    subst s
    refine ⟨u,c,t++rest,l,b,by rw [e,List.append_assoc],?_,hit⟩
    have ord := order_comp a.order (reverse_order a.order.diff)
    have cost := (pieces_flip es (orderOf vs cap w)).trans a.optimal
    rw [tail,List.reverse_append] at ord cost
    exact ⟨ys.reverse,ord,cost⟩

#print axioms NormalWord.ending
theorem outgoing_at {n u c : Int} {ss : List Slot} (pos : 0<n) (hc : 0≤c ∧ c<n)
    (hit : vec n ss u c=1) (leg : Legal n (outgoing n ss u)) :
    ∃ v, promote c false (outgoing n ss u)=v++[V c false] := by
  have j : vy n c (outgoing n ss u) ≠ 0 := by
    have e := walk_effect pos (vec_binary n ss u) binary_zero
      (vec_period _ _ _) (period_zero _) c
    rw [hit,zeroVec] at e
    unfold outgoing
    omega
  obtain ⟨d,v,e⟩ := promoted_last leg hc j
  cases d with
  | false => exact ⟨v,e⟩
  | true =>
    have m : V c true ∈ promote c false (outgoing n ss u) := by
      rw [e]; exact mem_cat.mpr (Or.inr (List.mem_cons_self _ _))
    exact False.elim (no_positive (vec_binary n ss u) _ _ (promote_sub m))

theorem starts_of_bit {n u c : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap≤n)
    (hc : 0≤c ∧ c<n) (hit : vec n (slots vs es cap) u c=1) (f : GoodFirst vs es u) :
    starts n (graphBoard n vs es cap) (V c true) := by
  obtain ⟨pi,o,p⟩ := f
  have ord := order_comp o (reverse_order o.diff)
  have cost := (pieces_flip es (u::pi)).trans p
  rw [List.reverse_cons] at ord cost
  obtain ⟨leg,done,len⟩ := graph_lift g h ord
  rw [cost] at len
  let ss := slots vs es cap
  let stem := routeStem n (graphRows vs cap) (graphOwn vs cap) (vec n ss) zeroVec (pi.reverse++[u])
  have e : graphWord n vs es cap (pi.reverse++[u])=stem++outgoing n ss u :=
    stem_eq n _ _ _ _ _ _
  rw [e] at leg done len
  have l := legal_parts leg
  obtain ⟨v,last⟩ := outgoing_at (side_size h).1 hc hit l.2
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
    dsimp only [w]
    rw [last,←List.append_assoc,undo_append]
    rfl
  rw [starts] at opt
  exact ⟨_,opt⟩

theorem all_first (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (pr : Private vs es cap) (s : Step) :
    starts n (graphBoard n vs es cap) s ↔ ∃ u c, 0≤c ∧ c<n ∧ s=V c true ∧
      GoodFirst vs es u ∧ vec n (slots vs es cap) u c=1 := by
  constructor
  · rintro ⟨w,opt⟩
    have norm := (canonical_solution g h m pr).mp opt
    obtain ⟨u,c,t,l,b,e,f,hit⟩ := norm.ending pr g h m
    rw [undo] at e
    have eq := tail_eq e
    refine ⟨u,c,l,b,?_,f,hit⟩
    cases s with
    | H i d => contradiction
    | V i d => cases d <;> simp [reverseStep] at eq ⊢ <;> exact eq
  · rintro ⟨u,c,l,b,rfl,f,hit⟩
    exact starts_of_bit g h ⟨l,b⟩ hit f

#print axioms all_first
end LoopLock.Normal
