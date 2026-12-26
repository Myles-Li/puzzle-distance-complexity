-- SPDX-License-Identifier: MIT
import TinyClose
/-!
明确区分两种有限对象。第一种是严格低于 65 的前缀可达盘面，第二种是
每一前缀都严格低于 65 的具体方向串，计入空串。两种对象分别给出无重复、
无遗漏的清单。这不限制最优代价平局时搜索还可能展开多少别的盘。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1200000

inductive Below : List Dir → Normal 5 → Prop
  | root : Below [] S
  | move {w x d} (past : Below w x) (legal : RealEdge 5 x (shift x d))
      (key : w.length+1+score 5 (shift x d)<65) :
        Below (w++[d]) (shift x d)

variable {w u : List Dir} {x y : Normal 5} {c k n i : Nat} {root extra : Table}

theorem Below.good (p : Below w x) : Path S w x := by
  induction p with
  | root => exact .stay
  | move _ legal key ih =>
    have rate := ih.price.2.trans cost
    have jump := unit_score legal
    exact ih.snoc ⟨legal,by omega⟩

theorem extend (p : Path x w y) (past : Below u x) : Below (u++w) y := by
  induction p generalizing u with
  | stay => simpa
  | @head x y d w good _ ih =>
    have price := past.good.price.2.trans cost
    have drop := good.2
    have z := ih (.move (d:=d) past good.1 (by omega))
    simpa using z

theorem exact_words : w∈words 63 S ↔ ∃ y, Below w y := by
  rw [word_iff _ (Nat.le_of_eq cost)]
  constructor
  · rintro ⟨y,p⟩; exact ⟨y,extend p .root⟩
  · rintro ⟨y,p⟩; exact ⟨y,p.good⟩

namespace Table

def inventory : Table → List (Normal 5)
  | .row c _ => [board c]
  | .fork l r => inventory l ++ inventory r

theorem inventory_size (t : Table) : t.inventory.length=t.size := by
  induction t with
  | row => rfl
  | fork l r hl hr => rw [inventory,List.length_append,hl,hr,size]

theorem inventory_mem (t : Table) :
    x∈t.inventory ↔ ∃ c a, t.Contains c a ∧ board c=x := by
  induction t with
  | row c a =>
    constructor
    · intro m
      have eq : x=board c := by simpa [inventory] using m
      exact ⟨c,a,⟨rfl,rfl⟩,eq.symm⟩
    rintro ⟨t,b,⟨rfl,rfl⟩,rfl⟩
    exact List.Mem.head _
  | fork l r hl hr =>
    rw [inventory,in_append,hl,hr]
    constructor
    · rintro (⟨c,a,m,e⟩ | ⟨c,a,m,e⟩)
      · exact ⟨c,a,Or.inl m,e⟩
      exact ⟨c,a,Or.inr m,e⟩
    rintro ⟨c,a,m,e⟩
    rcases (show l.Contains c a ∨ r.Contains c a from m) with z|z
    · exact Or.inl ⟨c,a,z,e⟩
    exact Or.inr ⟨c,a,z,e⟩

theorem inventory_fresh (t : Table) (ok : valid root t=true) : Distinct t.inventory := by
  induction t with
  | row => exact ⟨by simp,trivial⟩
  | fork l r hl hr =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [inventory]
    apply disjoint_append (hl ok.1.2) (hr ok.2)
    intro y a b
    obtain ⟨c,k,hm,e⟩ := (inventory_mem l).mp a
    obtain ⟨d,j,hn,f⟩ := (inventory_mem r).mp b
    obtain ⟨_,high,cap,_⟩ := ordered l ok.1.2 hm
    obtain ⟨low,_,room,_⟩ := ordered r ok.2 hn
    have := board_inj cap room (e.trans f.symm)
    omega

theorem inventory_iff (h : Window root root n)
    (ok : PairOK root extra root extra) (first : (root.lookup i).1=start) :
    x∈root.inventory ↔ ∃ g, Strict (RealEdge 5) (score 5) 1 65 S g x := by
  rw [inventory_mem]
  constructor
  · rintro ⟨c,a,m,rfl⟩
    exact ⟨_,(reached_aux h.1 64 (by omega) m).2.1⟩
  rintro ⟨g,p⟩
  obtain ⟨_,w,q,_⟩ := strict_direction p
  have initial : indexed root extra S (extra.lookup i).1 :=
    ⟨i,congrArg board first,rfl⟩
  obtain ⟨_,j,eq,_⟩ := (full_rule h.1 ok).all initial q
  exact ⟨_,_,root.lookup_in j,eq⟩

end Table

def Count (m : Nat) {T : Type} (P : T → Prop) :=
  ∃ l : List T, l.length=m ∧ Distinct l ∧ ∀ t, t∈l ↔ P t

theorem census (h : Table.Window root root n) (ok : PairOK root extra root extra)
    (first : (root.lookup i).1=start) (paths : (words 63 S).length=k) :
    Count n (fun x => ∃ g, Strict (RealEdge 5) (score 5) 1 65 S g x) ∧
    Count k (fun w => ∃ y, Below w y) :=
  ⟨⟨root.inventory,(root.inventory_size).trans h.2,Table.inventory_fresh root h.1,
      fun _ => Table.inventory_iff h ok first⟩,
    ⟨words 63 S,paths,words_distinct _ _,fun _ => exact_words⟩⟩

#print axioms census

end Geo.Tiny
