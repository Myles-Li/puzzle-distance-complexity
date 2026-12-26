-- SPDX-License-Identifier: MIT
-- 主框从根的负文字开始。外弧 false 正好在根为真时被选。
-- 半管 0 通向外弧，半管 1 通向内弧，入口三边按西、北、东排列。
import Automatic
namespace Ribbon
open DirectedTRVB ArcNet
variable {X : Type} [DecidableEq X]

def prioritize (xs : Enum X) (z : X) : Enum X where
  seq := z :: (others z xs).seq.map Subtype.val
  every := by
    intro x
    by_cases h : x = z
    · simp [h]
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨x,h⟩,(others z xs).every _,rfl⟩)
  clean := by
    refine ⟨?_,mapped (others z xs).clean (fun {_ _} => Subtype.eq)⟩
    intro mem
    obtain ⟨w,_,eq⟩ := List.mem_map.mp mem
    exact w.property eq

theorem prioritize_head (xs : Enum X) (z : X) :
    (prioritize xs z).seq.head? = some z := rfl

theorem prioritize_len (xs : Enum X) (z : X) :
    (prioritize xs z).seq.length = xs.seq.length := by
  rw [prioritize,List.length_cons,List.length_map]
  exact AIG.len_remove z xs
end Ribbon

namespace AIG.Frame
open FormulaCompile DirectedTRVB ArcNet Bosboom Junction
variable {I G B : Type} [DecidableEq I] [DecidableEq G] [DecidableEq B]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {f : Network B}
    {φ : Vertex I G → B} {z : I}

def anchor (z : I) : Signal I G := lit (.inl z,true)
def inputs (is : Enum I) (gs : Enum G) (z : I) :=
  Ribbon.prioritize (signals is gs) (anchor z)
def ring (is : Enum I) (gs : Enum G) (z : I) :=
  Bosboom.order (inputs is gs z) (AIG.constraints is gs) AIG.first

abbrev Program (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I)
    (f : Network B) (φ : Vertex I G → B) :=
  Realized (ring is gs z) (formula d) (AIG.constraints is gs) f φ

abbrev Done (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :=
  Plan.Done (Bosboom.base (ring is gs z))
    (Bosboom.constraints (formula d) (AIG.constraints is gs))

def braid (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) : Done d is gs z :=
  Ribbon.make (formula d) (inputs is gs z) (AIG.constraints is gs) (ring is gs z)

def grid (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :=
  Ribbon.grid (formula d) (inputs is gs z) (AIG.constraints is gs)

theorem head (is : Enum I) (gs : Enum G) (z : I) :
    (inputs is gs z).seq.head? = some (anchor z) := rfl

def data (p : Program d is gs z f φ) := labels (inputs is gs z) p (anchor z)
def slots (φ : Vertex I G → B) (z i : I) := outArc φ (anchor z) (raw i)

def packed (p : Program d is gs z f φ) : Panel I :=
  let e := data p
  { net := net e (collapsed f φ (anchor z)) true (fun _ => 0)
    real := DirectedTRVB.real e
    rest := DirectedTRVB.rest e
    count := DirectedTRVB.count e
    tag := tagged e (slots φ z)
    pipe := tagPipe e (slots φ z)
    decode := fun vs => readInputs (fromTree (inputs is gs z) p (anchor z) vs) }

def build (l : Layers d) (p : Program d is gs z f φ) (x : I → Bool) :=
  DirectedTRVB.build (data p) (collapsed f φ (anchor z)) true (x z) (fun _ => 0)
    (Cubic.insert (realizedK p (anchor z) (liftInputs l x)))

theorem read_anchor {w : Signal I G → Bool} (sat : Sat (formula d) w) (z : I) :
    w (anchor z) = !(readInputs w z) :=
  FormulaCompile.rails sat (.inl z,true)

theorem outer_ne {W : Type} {k : Edge W → Bool} (out : Marked.Out k) :
    k (outer true) = !(k (outer false)) :=
  Marked.out_not out (outer false)

theorem forward (l : Layers d) (p : Program d is gs z f φ) {x : I → Bool}
    (h : eval l x = true) :
    let a := packed p
    let ws := build l p x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  let w := liftInputs l x
  have sat : Sat (formula d) w := AIG.completeness l h
  have original : readInputs w = x := untouched l x
  let k := realizedK p (anchor z) w
  obtain ⟨hk,vals⟩ := forward_net p (anchor z) sat
  have base : k (outer false) = !(w (anchor z)) := by
    have eq := vals (anchor z)
    rw [z_outer] at eq
    exact eq
  have branch : k (outer true) = !(x z) := by
    rw [outer_ne (k := k) hk.1,base,read_anchor sat,original]
    simp
  obtain ⟨tr,len,mem,_⟩ := build_correct (data p) (collapsed f φ (anchor z)) true
    (x z) (fun _ => 0) (Cubic.restore hk) branch
  let ws := build l p x
  have val (i : I) : k (slots φ z i) = !(x i) :=
    (vals (raw i)).trans (congrArg Bool.not (congrFun original i))
  refine ⟨⟨tr,len⟩,?_,?_⟩
  · funext i
    let a := slots φ z i
    have ok : readArcs (data p) ws a = true ↔ k a = true :=
      (read_iff _ _ a).symm.trans (mem (.arc a))
    have eq : k a = !(x i) := val i
    rw [eq] at ok
    change (!(readArcs (data p) ws a)) = x i
    cases r : readArcs (data p) ws a <;> cases t : x i <;> simp [r,t] at ok ⊢
  · intro j s
    exact (mem _).trans (pins_value hk.1 _ _ val j s)

theorem backward (l : Layers d) (p : Program d is gs z f φ)
    {vs : List Nat} {i : Bool}
    (tr : Tree (packed p).net ((packed p).remaining i) vs) :
    let a := packed p
    eval l (a.decode vs) = true ∧ a.decode vs z = i ∧
      a.Labels vs (a.decode vs) ∧ vs.length = a.count := by
  change Tree (net (data p) (collapsed f φ (anchor z)) true (fun _ => 0))
    (remaining (data p) i) vs at tr
  obtain ⟨hk,root,len,_⟩ := DirectedTRVB.reverse tr
  let w := extractAssignment φ (anchor z) (readArcs (data p) vs)
  have sat : Sat (formula d) w := backward_net p (anchor z) hk
  have eq : w (anchor z) = !(readArcs (data p) vs (outer false)) := by
    dsimp only [w,extractAssignment]
    rw [z_outer]
  rw [read_anchor sat,←outer_ne hk.1,root] at eq
  have same : readInputs w z = i := by
    cases left : readInputs w z <;> cases i <;> simp [left] at eq ⊢
  exact ⟨AIG.soundness l sat,same,read_together tr (slots φ z),len⟩

theorem mark_properties (p : Program d is gs z f φ) :
    let a := packed p
    DirectedTRVB.Fields a.net Q P a.real ∧ distinct a.ids ∧
    a.ids.length = 3 * a.count + 2 ∧ Marked.Injective a.tag ∧
    Marked.Injective a.pipe ∧ (∀ j, a.pipe j ∈ a.rest) := by
  let m := slots φ z
  have src : Marked.Injective (fun j => (m j).1) :=
    fun {_ _} he => input_inj (Bosboom.inject_sources p (anchor z) he)
  refine ⟨fields (data p) _ true,ids_clean (data p),ids_len (data p),
    pin_ids _ src,pipe_ids _ src,?_⟩
  intro j
  exact (active_pin (data p) m j (off_root p (by simp [raw,anchor,lit]))).1

end AIG.Frame

