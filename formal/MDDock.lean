-- SPDX-License-Identifier: MIT
-- 每个局部单元拥有独立的牌。全局牌表是这些表的有序拼接。
import MDTrailWord
import MDVPrice

namespace MDJoin
open MDVisit MDScene
set_option maxHeartbeats 1000000
variable {I A B : Type}

def pack (f : I → List A) : List I → List A
  | [] => []
  | i::l => f i ++ pack f l

theorem mem_cat {x : A} {a b : List A} : x∈a++b ↔ x∈a ∨ x∈b := by
  induction a with
  | nil => simp
  | cons h a ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem mem_pack {l : List I} {f : I → List A} {x : A} :
    x∈pack f l ↔ ∃ i, i∈l ∧ x∈f i := by
  induction l with
  | nil => simp [pack]
  | cons i l ih =>
    rw [pack,mem_cat,ih]
    constructor
    · rintro (h|⟨j,m,n⟩)
      · exact ⟨i,by simp,h⟩
      exact ⟨j,by simp [m],n⟩
    rintro ⟨j,m,h⟩
    rcases List.mem_cons.mp m with e|r
    · subst j; exact Or.inl h
    exact Or.inr ⟨j,r,h⟩

theorem map_pack (g : A → B) (f : I → List A) (l : List I) :
    (pack f l).map g=pack (fun i => (f i).map g) l := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [pack,List.map_append,ih]

theorem clean_cat {u v : List A} : Fresh (u++v) ↔
    Fresh u ∧ Fresh v ∧ ∀ x, x∈u → x∈v → False := by
  induction u with
  | nil => simp [Fresh]
  | cons a u ih =>
    rw [List.cons_append,Fresh,ih,Fresh]
    constructor
    · rintro ⟨neg,hu,hv,cut⟩
      refine ⟨⟨fun e => neg (mem_cat.mpr (.inl e)),hu⟩,hv,?_⟩
      intro x h k
      rcases List.mem_cons.mp h with eq|inside
      · subst x; exact neg (mem_cat.mpr (.inr k))
      exact cut _ inside k
    rintro ⟨⟨n,hu⟩,hv,cut⟩
    refine ⟨?_,hu,hv,fun x h => cut x (by simp [h])⟩
    intro e
    exact (mem_cat.mp e).elim n (cut a (by simp))

theorem clean_pack {f : I → List A} {l : List I}
    (uniq : Fresh l) (clean : ∀ i, Fresh (f i))
    (only : ∀ i j x, x∈f i → x∈f j → i=j) : Fresh (pack f l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [pack,clean_cat]
    refine ⟨clean _,ih uniq.2,?_⟩
    intro x hx m
    obtain ⟨j,hj,h⟩ := mem_pack.mp m
    exact uniq.1 ((only _ _ _ h hx) ▸ hj)

theorem clean_split {f : I → List A} {l : List I} (h : Fresh (pack f l))
    {i j : I} (p : i∈l) (q : j∈l) {x : A} (a : x∈f i) (b : x∈f j) : i=j := by
  induction l with
  | nil => contradiction
  | cons k l ih =>
    rw [pack,clean_cat] at h
    rcases List.mem_cons.mp p with e|p <;> rcases List.mem_cons.mp q with d|q
    · exact e.trans d.symm
    · subst i; exact False.elim (h.2.2 _ a (mem_pack.mpr ⟨j,q,b⟩))
    · subst j; exact False.elim (h.2.2 _ b (mem_pack.mpr ⟨i,p,a⟩))
    exact ih h.2.1 p q

structure Dock (I : Type) where
  ids : List I
  all : ∀ i, i∈ids
  clean : Fresh ids
  part : I → Piece
  well : ∀ i, Well (part i)
  src : ∀ i j c, c∈(part i).core++(part i).outs → c∈(part j).core++(part j).outs → i=j
  dst : ∀ i j c, c∈(part i).core++(part i).ins → c∈(part j).core++(part j).ins → i=j

namespace Dock
variable (D : Dock I)
def init (i : I) := (D.part i).tiles
def register (bank : I → Stock) := pack bank D.ids
def base := D.register D.init

theorem mem {bank : I → Stock} {p : Cell × Cell} :
    p∈D.register bank ↔ ∃ i, p∈bank i :=
  mem_pack.trans ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,D.all i,h⟩⟩

theorem mapped (f : Cell × Cell → Cell) {bank : I → Stock} {c : Cell} :
    c∈(D.register bank).map f ↔ ∃ i, c∈(bank i).map f := by
  rw [register,map_pack,mem_pack]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,D.all i,h⟩⟩

theorem start : Fresh (D.base.map Prod.fst) := by
  rw [base,register,map_pack]
  apply clean_pack D.clean (fun i => (D.well i).sourceFresh)
  exact fun i j x h k => D.src i j x (((D.well i).source x).mp h)
    (((D.well j).source x).mp k)

theorem endOK : Fresh (D.base.map Prod.snd) := by
  rw [base,register,map_pack]
  apply clean_pack D.clean (fun i => (D.well i).targetFresh)
  exact fun i j x h k => D.dst i j x (((D.well i).target x).mp h)
    (((D.well j).target x).mp k)

theorem unique {bank : I → Stock} (ok : Fresh ((D.register bank).map Prod.fst))
    {i j : I} {x : Cell} (a : x∈(bank i).map Prod.fst) (b : x∈(bank j).map Prod.fst) :
    i=j := by
  rw [register,map_pack] at ok
  exact clean_split ok (D.all i) (D.all j) a b

variable [DecidableEq I]
def advance (bank : I → Stock) (i : I) (x y : Cell) (j : I) :=
  if i=j then move (bank i) x y else bank j

theorem together {bank : I → Stock} (ok : Fresh ((D.register bank).map Prod.fst))
    {i : I} {x y z : Cell} (hit : (y,z)∈bank i) :
    move (D.register bank) x y=D.register (advance bank i x y) := by
  unfold move register
  rw [map_pack]
  apply congrArg (fun f => pack f D.ids)
  funext j
  by_cases eq : i=j
  · subst j; simp only [advance,ite_true,move]
  rw [advance,if_neg eq]
  exact fixed_off (fun m => eq (D.unique ok (List.mem_map.mpr ⟨_,hit,rfl⟩) m))

end Dock
end MDJoin

