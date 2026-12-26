-- 将构造词的首尾两个纯竖步段重排，在两端指定私有列。
import LoopPromote
namespace LoopLock.Sharp
open Step

def routeStem (n : Int) (rows : List Int) (own : Int → Int) (y : Int → Int → Int)
    (a : Int → Int) : List Int → Word
  | [] => []
  | v::vs => walk a (y v) n.toNat ++
      (pushRows (block rows own v) ++ routeStem n rows own y (y v) vs)

theorem stem_eq (n : Int) (rows : List Int) (own : Int → Int) (y : Int → Int → Int)
    (a : Int → Int) (mid : List Int) (z : Int) :
    route n rows own y a (mid++[z]) =
    routeStem n rows own y a (mid++[z]) ++ walk (y z) zeroVec n.toNat := by
  induction mid generalizing a with
  | nil => simp [route,routeStem,List.append_assoc]
  | cons i mid ih =>
    rw [List.cons_append,route,routeStem,ih,List.append_assoc,List.append_assoc]

def center (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (a : Int)
    (mid : List Int) (z : Int) : Word :=
  let R := graphRows vs cap
  let u := graphOwn vs cap
  let y := vec n (slots vs es cap)
  pushRows (block R u a) ++ routeStem n R u y (y a) (mid++[z])

def incoming (n : Int) (ss : List Slot) (a : Int) := walk zeroVec (vec n ss a) n.toNat
def outgoing (n : Int) (ss : List Slot) (z : Int) := walk (vec n ss z) zeroVec n.toNat

theorem route_eq (n : Int) (vs : List Int) (es : List Slot) (cap : Nat)
    (a : Int) (mid : List Int) (z : Int) :
    graphWord n vs es cap (a::(mid++[z])) =
      incoming n (slots vs es cap) a ++
      (center n vs es cap a mid z ++ outgoing n (slots vs es cap) z) := by
  rw [graphWord,route,stem_eq]
  simp only [incoming,center,outgoing,List.append_assoc]

def boundWord (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (a : Int)
    (mid : List Int) (z : Int) : Word :=
  let ss := slots vs es cap
  promote (privateCol ss a) true (incoming n ss a) ++
    (center n vs es cap a mid z ++ promote (privateCol ss z) false (outgoing n ss z))

theorem bound_run (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (a : Int)
    (mid : List Int) (z : Int) (p : Cell) :
    run n p (boundWord n vs es cap a mid z) =
    run n p (graphWord n vs es cap (a::(mid++[z]))) := by
  rw [route_eq]
  simp only [boundWord,run_append,incoming,outgoing]
  rw [promote_run (walk_vertical _ _ _),promote_run (walk_vertical _ _ _)]

theorem bound_size (n : Int) (vs : List Int) (es : List Slot) (cap : Nat) (a : Int)
    (mid : List Int) (z : Int) :
    (boundWord n vs es cap a mid z).length =
    (graphWord n vs es cap (a::(mid++[z]))).length := by
  rw [route_eq]
  simp only [boundWord,List.length_append,promote_size]

theorem legal_parts {n : Int} {u v : Word} (h : Legal n (u++v)) : Legal n u ∧ Legal n v :=
  ⟨⟨fun _ _ m => h.row _ _ (mem_cat.mpr (Or.inl m)),
      fun _ _ m => h.col _ _ (mem_cat.mpr (Or.inl m))⟩,
    ⟨fun _ _ m => h.row _ _ (mem_cat.mpr (Or.inr m)),
      fun _ _ m => h.col _ _ (mem_cat.mpr (Or.inr m))⟩⟩

theorem bound_spec {n a z : Int} {mid vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs (a::(mid++[z]))) :
    let w := boundWord n vs es cap a mid z
    Legal n w ∧ Reaches n (graphBoard n vs es cap) w ∧
    (w.length : Int)=charge vs.length cap (pieces es (a::(mid++[z]))) := by
  have e := graph_lift g h ord
  have t := e.1
  rw [route_eq] at t
  have l := legal_parts t
  have r := legal_parts l.2
  refine ⟨(promote_legal l.1 _ _).append (r.1.append (promote_legal r.2 _ _)),?_,?_⟩
  · intro p hp
    rw [bound_run]
    exact e.2.1 p hp
  · rw [bound_size]; exact e.2.2

theorem promoted_ends {n a z : Int} {mid vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap ≤ n) (ord : Order vs (a::(mid++[z])))
    (am : (a,a) ∈ slots vs es cap) (zm : (z,z) ∈ slots vs es cap) :
    let ss := slots vs es cap
    let w := boundWord n vs es cap a mid z
    (∃ d rest, w=V (privateCol ss a) d::rest) ∧
    (∃ d rest, w=rest++[V (privateCol ss z) d]) := by
  have t := (graph_lift g h ord).1
  rw [route_eq] at t
  have l := legal_parts t
  have r := legal_parts l.2
  have sn := columns_fit g h
  have nn := (side_size h).1
  let ss := slots vs es cap
  have i : vy n (privateCol ss a) (incoming n ss a) ≠ 0 := by
    have e := walk_effect nn binary_zero (vec_binary n ss a) (period_zero _)
      (vec_period _ _ _) (privateCol ss a)
    rw [private_value sn am,if_pos rfl,zeroVec,Int.zero_add] at e
    unfold incoming
    omega
  have j : vy n (privateCol ss z) (outgoing n ss z) ≠ 0 := by
    have e := walk_effect nn (vec_binary n ss z) binary_zero
      (vec_period _ _ _) (period_zero _) (privateCol ss z)
    rw [private_value sn zm,if_pos rfl,zeroVec] at e
    unfold outgoing
    omega
  obtain ⟨d,u,hu⟩ := promoted_first l.1 (private_valid sn am) i
  obtain ⟨b,v,hv⟩ := promoted_last r.2 (private_valid sn zm) j
  dsimp only [boundWord]
  constructor
  · rw [hu,List.cons_append]
    exact ⟨d,_,rfl⟩
  · rw [hv,←List.append_assoc,←List.append_assoc]
    exact ⟨b,_,rfl⟩

#print axioms bound_spec
#print axioms promoted_ends
end LoopLock.Sharp
