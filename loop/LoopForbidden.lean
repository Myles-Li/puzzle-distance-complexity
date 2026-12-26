-- 在 Hamilton 路端点之外选私有坐标。任何保留该列首步或尾步的解都达到二段下界。
import LoopEdgeCost
import LoopNetwork
namespace LoopLock.Sharp
open Step Network

def privateCol (ss : List Slot) (u : Int) : Int := (index (u,u) ss : Int)

theorem pad_mem {vs : List Int} {es : List Slot} {cap : Nat} {u : Int}
    (m : u ∈ vs) (lt : degree es u < (cap : Int)) : (u,u) ∈ pad es cap vs := by
  induction vs with
  | nil => simp at m
  | cons v vs ih =>
    rw [pad,mem_cat]
    rcases List.mem_cons.mp m with e|e
    · subst v
      left
      have t := Int.toNat_of_nonneg (show 0≤(cap : Int)-degree es u by omega)
      cases a : ((cap : Int)-degree es u).toNat with
      | zero => rw [a] at t; omega
      | succ k => rw [privateSlots]; exact List.mem_cons_self _ _
    · exact Or.inr (ih e)

theorem private_mem {vs : List Int} {es : List Slot} {cap : Nat} {u : Int}
    (m : u ∈ vs) (lt : degree es u < (cap : Int)) : (u,u) ∈ slots vs es cap :=
  mem_cat.mpr (Or.inr (pad_mem m lt))

theorem private_valid {n u : Int} {ss : List Slot}
    (ge : (ss.length : Int)≤n) (m : (u,u) ∈ ss) :
    0≤privateCol ss u ∧ privateCol ss u<n := by
  have p := index_lt m
  unfold privateCol
  omega

theorem private_value {n u : Int} {ss : List Slot}
    (ge : (ss.length : Int)≤n) (m : (u,u) ∈ ss) (i : Int) :
    vec n ss i (privateCol ss u) = if i=u then 1 else 0 := by
  have v := private_valid ge m
  rw [vec,Int.emod_eq_of_lt v.1 v.2]
  simp [privateCol,entry,at_index m,bit]

theorem private_trip {n u : Int} {ss : List Slot} {pi : List Int}
    (ge : (ss.length : Int)≤n) (m : (u,u) ∈ ss) (d : distinct pi) :
    trip (fun i => vec n ss i (privateCol ss u)) 0 pi ≤ 2 := by
  let x := fun i => vec n ss i (privateCol ss u)
  have t : mass x pi ≤ 1 := by
    rw [mass_isum]
    have e : isum (fun i => norm (x i)) pi = isum (fun i => if i=u then 1 else 0) pi := by
      apply isum_ext
      intro i _
      dsimp only [x]
      rw [private_value ge m]
      split <;> decide
    rw [e,isum_indicator d]
    split <;> decide
  have a := trip_append x 0 [] pi
  rw [List.nil_append,trip,show norm 0 = 0 by decide] at a
  change trip x 0 pi ≤ 2
  omega

def NonEnd (vs : List Int) (es : List Slot) (u : Int) : Prop :=
  ∀ pi, Order vs pi → path es pi → ∀ xs, pi≠u::xs ∧ pi≠xs++[u]

theorem short_private {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (few : (w.length : Int)<charge vs.length cap 2) :
    ∃ chosen,
      let pi := (scan chosen w).map (graphOwn vs cap)
      let c := privateCol (slots vs es cap) u
      let x := fun r => graphBits n vs es cap r c
      Order vs pi ∧ path es pi ∧
      cost n c w ≤ trip x 0 (scan chosen w)+1 ∧
      vy n c w=0 ∧ Reads n c x chosen 0 w := by
  obtain ⟨chosen,ord,p,t⟩ := short_scan g h m legal done few
  have sn := columns_fit g h
  have v := private_valid sn a
  obtain ⟨le,net,r⟩ := t _ v.1 v.2
  have tr := private_trip sn a ord.diff
  have cheap : cost n (privateCol (slots vs es cap) u) w≤3 := by omega
  rw [←trip_map] at le
  exact ⟨chosen,ord,p,le,net,r cheap⟩

theorem ends {xs : List Int} (p : 0<xs.length) :
    ∃ ys z, xs=ys++[z] := by
  induction xs with
  | nil => simp at p
  | cons a xs ih =>
    by_cases h : 0<xs.length
    · obtain ⟨ys,z,e⟩ := ih h
      exact ⟨a::ys,z,by rw [e]; rfl⟩
    · have t : xs=[] := by
        cases xs with
        | nil => rfl
        | cons _ _ => simp at h
      subst xs; exact ⟨[],a,rfl⟩

theorem forbidden_first {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    {w : Word} {d : Bool} {rest : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap) (non : NonEnd vs es u)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (first : w=V (privateCol (slots vs es cap) u) d::rest) :
    charge vs.length cap 2 ≤ (w.length : Int) := by
  by_cases e : (w.length : Int)<charge vs.length cap 2
  · obtain ⟨chosen,ord,p,le,net,rd⟩ := short_private g h m a legal done e
    have len := ord.len g.points
    rw [List.length_map] at len
    cases t : scan chosen w with
    | nil => rw [t,List.length_nil] at len; omega
    | cons r rs =>
      have neq : graphOwn vs cap r≠u := by
        intro eq
        apply (non _ ord p (rs.map (graphOwn vs cap))).1
        rw [t,List.map_cons,eq]
      have z : graphBits n vs es cap r (privateCol (slots vs es cap) u)=0 := by
        rw [graphBits,private_value (columns_fit g h) a,if_neg neq]
      subst w
      have b := first_cost rd net t z
      rw [t] at le; omega
  · omega

theorem forbidden_last {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    {w : Word} {d : Bool} {rest : Word}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap) (non : NonEnd vs es u)
    (legal : Legal n w) (done : Reaches n (graphBoard n vs es cap) w)
    (last : w=rest++[V (privateCol (slots vs es cap) u) d]) :
    charge vs.length cap 2 ≤ (w.length : Int) := by
  by_cases e : (w.length : Int)<charge vs.length cap 2
  · obtain ⟨chosen,ord,p,le,net,rd⟩ := short_private g h m a legal done e
    have len := ord.len g.points
    rw [List.length_map] at len
    obtain ⟨rs,r,t⟩ := ends (xs:=scan chosen w) (by omega)
    have neq : graphOwn vs cap r≠u := by
      intro eq
      apply (non _ ord p (rs.map (graphOwn vs cap))).2
      rw [t,List.map_append,List.map_cons,List.map_nil,eq]
    have z : graphBits n vs es cap r (privateCol (slots vs es cap) u)=0 := by
      rw [graphBits,private_value (columns_fit g h) a,if_neg neq]
    subst w
    have b := last_cost rd net t z
    rw [t] at le; omega
  · omega

#print axioms forbidden_first
#print axioms forbidden_last
end LoopLock.Sharp
