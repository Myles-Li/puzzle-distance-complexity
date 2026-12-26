-- SPDX-License-Identifier: MIT
-- 两段任意长度的管身与对角开关组合。四种选端和题面状态共用管身。
import Diagonal

namespace Upper
open TileCharge Units Pipe Side

namespace Pipe.Mosaic

-- 同一组拼圈同时为任意端口供路。
def Wound (a : Mosaic) (s : List Hop) :=
  Loop s ∧ SameSpace a.raw (net s) ∧ ∀ p d, a.Free p d → wall p d ∈ s

theorem wind {a : Mosaic} (h : a.Legal) : ∃ s, a.Wound s := exists_loop h

variable {a : Mosaic} {s : List Hop} {p : Cell} {d : Side} {P : Cell → Prop}

theorem Wound.cover (h : a.Wound s) (i : Cell) : Has (net s) i ↔ a.Occ i :=
  (h.2.1.same i).symm.trans (a.cover i)

theorem Wound.enter (h : a.Wound s) (free : a.Free p d) (cl : Closed (net s) P)
    (atdoor : Open P (cap p d)) : All P (net s) :=
  h.1.fire (h.2.2 _ _ free) cl (by rwa [cap_gate])

theorem Wound.wall_in (h : a.Wound s) (free : a.Free p d) {i : Cell} (hi : Pad (wall p d).dst i) :
    Has (net s) i := ⟨_,List.mem_map.mpr ⟨_,h.2.2 _ _ free,rfl⟩,(box_pad _ _).mpr hi⟩

theorem Wound.count (h : a.Wound s) :
    total Unit.boxes (net s) = a.count ∧ total Unit.dots (net s) = 0 :=
  ⟨h.2.1.boxes.symm.trans a.totals.1,h.2.1.dots.symm.trans a.totals.2⟩

theorem Wound.packed (h : a.Wound s) (legal : a.Legal) : Packed (net s) :=
  h.2.1.pack.mp (Mosaic.packed legal)

end Pipe.Mosaic

namespace Diagonal

-- 下列为两末端虚拟的 4×4 原点。左半砖仅占其中的右半。
def capOrigin (o : Cell) : Bool → Cell
  | false => atC o (-4) (-2)
  | true => atC o 2 0

def face : Bool → Side | false => east | true => west

theorem cap_tip (o : Cell) (b : Bool) : cap (capOrigin o b) (face b) = tip o b := by
  cases b <;> simp [capOrigin,atC,cap,face,tip] <;> omega

theorem cap_access (o : Cell) (b : Bool) :
    Pad (wall (capOrigin o b) (face b)).dst (tip o b) ∧
    Pad (wall (capOrigin o b) (face b)).dst (seed o b) := by
  cases b <;> simp [capOrigin,atC,face,tip,seed,Pad,wall,Hop.dst,tile] <;> omega

structure Halves where
  o : Cell
  part : Bool → Mosaic

namespace Halves
def Legal (a : Halves) :=
  (∀ b, (a.part b).Legal) ∧
  (∀ b, (a.part b).Free (capOrigin a.o b) (face b)) ∧
  (∀ i, (a.part false).Occ i → ¬ (a.part true).Occ i) ∧
  (∀ b i, (a.part b).Occ i → Window a.o i → Rim a.o i)

def build (a : Halves) (s : Bool → List Hop) (b z : Bool) : Net :=
  (net (s false) ++ net (s true)) ++ center a.o b z

variable {a : Halves} {s : Bool → List Hop} {P : Cell → Prop}

theorem wind (h : a.Legal) : ∃ s : Bool → List Hop, ∀ b, (a.part b).Wound (s b) := by
  obtain ⟨l,f⟩ := Mosaic.wind (h.1 false)
  obtain ⟨r,g⟩ := Mosaic.wind (h.1 true)
  exact ⟨fun b => if b then r else l, by intro b; cases b <;> assumption⟩

theorem packed (h : a.Legal) (w : ∀ b, (a.part b).Wound (s b)) (b z : Bool) :
    Packed (a.build s b z) := by
  obtain ⟨legal,_,dis,locality⟩ := h
  rw [build,pack_cat,pack_cat]
  refine ⟨⟨(w false).packed (legal _),(w true).packed (legal _),?_⟩,center_packed _ _ _,?_⟩
  · exact fun i hi g => dis i (((w false).cover _).mp hi) (((w true).cover _).mp g)
  · intro i hi g
    have bounds := window g
    have safe (k : Bool) (mem : Has (net (s k)) i) :=
      locality k i (((w k).cover _).mp mem) bounds.1
    exact bounds.2 ((has_cat.mp hi).elim (safe false) (safe true))

theorem costs (w : ∀ b, (a.part b).Wound (s b)) (b z : Bool) :
    total Unit.boxes (a.build s b z) = (a.part false).count + (a.part true).count + 3 ∧
    total Unit.dots (a.build s b z) = price b z := by
  obtain ⟨u,v⟩ := Diagonal.costs a.o b z
  simp only [build,total_cat,(w false).count.1,(w true).count.1,(w false).count.2,
    (w true).count.2,u,v,Nat.zero_add,and_self]

theorem boards (a : Halves) (s : Bool → List Hop) (b c z : Bool) (m : Mark) :
    Unit.box m ∈ a.build s b z ↔ Unit.box m ∈ a.build s c z := by
  rw [build,build,mem_cat,mem_cat (q := center a.o c z),same_marks a.o b c z m]

theorem ignite {b z : Bool} {p : Cell} {d : Side} (h : a.Legal)
    (w : ∀ j, (a.part j).Wound (s j)) (entry : (a.part b).Free p d)
    (cl : Closed (a.build s b z) P) (atdoor : Open P (cap p d)) :
    All P (a.build s b z) := by
  rw [build,closed_cat,closed_cat] at cl
  have localCl (k : Bool) : Closed (net (s k)) P := by
    cases k
    · exact cl.1.1
    · exact cl.1.2
  have inL (k : Bool) := (w k).wall_in (h.2.1 k) (cap_access a.o k).1
  have inS (k : Bool) := (w k).wall_in (h.2.1 k) (cap_access a.o k).2
  have first := (w b).enter entry (localCl b) atdoor
  obtain ⟨gate,done⟩ := pass cl.2 (first _ (inL b)) (first _ (inS b))
  rw [← cap_tip] at gate
  have second := (w (!b)).enter (h.2.1 _) (localCl _) gate
  have both (k : Bool) : All P (net (s k)) := by
    cases b <;> cases k <;> first | exact first | exact second
  rw [build,all_cat,all_cat]
  exact ⟨⟨both false,both true⟩,done (second _ (inS _))⟩

#print axioms wind
#print axioms ignite
#print axioms costs
#print axioms boards
#print axioms packed


end Halves
end Diagonal
end Upper
