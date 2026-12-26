-- SPDX-License-Identifier: MIT
import SiteArm

namespace Tiles.Job
open Coarse TileCharge Blocks DirectedTRVB Cubic RibbonLayout Mosaic
variable {W : Type} [DecidableEq W] (j : Job W)

abbrev Back (x : Piece) := j.picture.Ground j.u j.seat x

theorem rail_origin (v : V W) (k : Fin 4) :
    j.Back (j.a.beginAt (.rigid v),k.val) := by
  cases v with
  | none => exact .inl ⟨k,.refl _ _⟩
  | some w =>
    have f (t : Tube W) (a : t ≠ root) (b : t ≠ cut)
        (z : j.nodeTint (some w) false k.val=idPipe j.u t)
        (p : j.seat t=(j.a.loc (some w,false),k.val)) :
        j.Back (j.a.beginAt (.rigid (some w)),k.val) := by
      refine .inr ⟨t,(ordinary_iff _ _).mpr ⟨a,b⟩,?_,?_⟩
      · exact (congrFun (j.dyeNode _ _) _).trans z
      · rw [p]; exact .refl _ _
    rcases qfour k with rfl|rfl|rfl|rfl
    · exact f (.center w) (by simp [root]) (by simp [cut]) rfl rfl
    · exact f (.rail w 0) (by simp [root]) (by simp [cut]) rfl rfl
    · exact f (.rail w 1) (by simp [root]) (by simp [cut]) rfl rfl
    · exact f (.rail w 2) (by simp [root]) (by simp [cut]) rfl rfl

theorem rail_back (v : V W) (s : Bool) (k : Fin 4) :
    j.Back ((if s then j.a.loc (v,true) else j.a.beginAt (.rigid v)),k.val) := by
  cases s
  · exact j.rail_origin v k
  · have a := j.bus_link (v:=v) (Nat.le_refl _) k
    rw [j.bus_end] at a
    exact (j.rail_origin v k).move a

theorem node_seat (v : V W) (s : Bool) (k : Nat) (t : Tube W) (a : t ≠ root) (b : t ≠ cut)
    (z : j.nodeTint v s k=idPipe j.u t) (p : j.seat t=(j.a.loc (v,s),k)) :
    j.Back (j.a.loc (v,s),k) := by
  refine .inr ⟨t,(ordinary_iff _ _).mpr ⟨a,b⟩,(congrFun (j.dyeNode v s) k).trans z,?_⟩
  rw [p]; exact .refl _ _

theorem high (w : W) (s : Bool) (k : Nat) (h : k=4 ∨ k=5 ∨ k=6 ∨ k=7) :
    j.Back (j.a.loc (some w,s),k) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact j.node_seat _ _ _ (.tooth w s) (by simp [root]) (by simp [cut]) rfl rfl
  · exact j.node_seat _ _ _ (.direct (some w) s) (by simp [root]) (by simp [cut]) rfl rfl
  · exact j.node_seat _ _ _ (.spoke w s (j.leadBit w s)) (by simp [root]) (by simp [cut])
      rfl (by simp [seat])
  · exact j.node_seat _ _ _ (.spoke w s (!j.leadBit w s)) (by simp [root]) (by simp [cut])
      rfl (by simp [seat])

theorem b0_back (k : Nat) (h : k=0 ∨ k=1) : j.Back (j.a.loc (none,false),k) := by
  rcases h with rfl|rfl
  · exact j.node_seat _ _ _ (.direct none false) (by simp [root]) (by simp [cut]) rfl
      (by simp [seat])
  · exact j.node_seat _ _ _ (.twin false) (by simp [root]) (by simp [cut]) rfl rfl

theorem channel_back (v : V W) (s i b : Bool) :
    j.Back (j.a.loc (v,s),j.channel v s i b) := by
  cases v with
  | none =>
    cases s
    · apply j.b0_back
      cases i <;> cases b <;> simp [channel]
    · cases i <;> cases b
      · exact j.rail_back none true 0
      · exact j.rail_back none true 1
      · exact j.rail_back none true 2
      · exact j.rail_back none true 3
  | some w =>
    apply j.high
    simp only [channel]
    split <;> cases b <;> decide

theorem tee_eight (s : Bool) (r f g : Face) {k : Nat} (h : k∈(tee s r f g).nums) : k<8 := by
  simp only [Chart.nums,tee,List.map_cons,List.map_nil,move,List.mem_cons,List.not_mem_nil,
    or_false] at h
  cases s <;> by_cases e : r.gap f = 1 <;> by_cases d : r.gap g = 3 <;> simp [e,d] at h <;> omega

theorem point_back (v : V W) (s : Bool) {k : Nat} (h : k∈(j.node v s).nums) :
    j.Back (j.a.loc (v,s),k) := by
  cases v with
  | none =>
    cases s
    · apply j.b0_back
      simpa [node,thin,Chart.nums,Blocks.joint] using h
    · have m : k<4 := by simp [node,Blocks.last,Chart.nums] at h; omega
      exact j.rail_back none true ⟨k,m⟩
  | some w =>
    have m := tee_eight _ _ _ _ h
    by_cases a : k<4
    · cases s
      · exact j.rail_back (some w) false ⟨k,a⟩
      · exact j.rail_back (some w) true ⟨k,a⟩
    · exact j.high _ _ k (by omega)

theorem slot_back {e : Edge W} {i : Nat} (p : 0<i) (h : i≤(j.strand e).len) (b : Bool) :
    j.Back ((j.strand e).pos i,j.index e i b) :=
  (j.channel_back _ _ _ _).move (j.arm_link p h b)

theorem star_four (f g : Face) {k : Nat} (h : k∈(star f g).nums) :
    k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by
  cases u : petal f g <;> by_cases a : f.opposite=g <;>
    simp [Chart.nums,star,move,u,a] at h <;> omega

theorem star_back (e : Edge W) {k : Nat} (h : k∈(j.relay (.free e) 1).nums) :
    j.Back ((j.strand e).pos 1,k) := by
  have lo (b : Bool) := j.slot_back (e:=e) (i:=1) (by decide)
    (Nat.le_of_lt (j.long (.free e))) b
  simp only [j.one_eq] at lo
  have hi (b : Bool) := (j.channel_back e.1 true e.2 b).move
    ((j.star_step e b).link j.checked).symm
  rcases star_four _ _ h with rfl|rfl|rfl|rfl
  · exact lo true
  · exact lo false
  · exact hi true
  · exact hi false

theorem relay_back {e : Link W} {i k : Nat} (p : 0<i) (t : i<(j.a.edge e).len)
    (h : k∈(j.relay e i).nums) : j.Back ((j.a.edge e).pos i,k) := by
  cases e with
  | rigid v =>
    have z : k<4 := by simp [Chart.nums,relay,wide,Blocks.joint] at h; omega
    exact (j.rail_origin v ⟨k,z⟩).move (j.bus_link (v:=v) (i:=i) (Nat.le_of_lt t) ⟨k,z⟩)
  | free e =>
    by_cases a : i=1
    · subst i
      exact j.star_back e h
    have y : 1<i := by omega
    have back (b : Bool) := j.slot_back (e:=e) p (Nat.le_of_lt t) b
    simp only [j.mid_eq (e:=e) y t] at back
    simp [Chart.nums,relay,a,thin,Blocks.joint] at h
    rcases h with rfl|rfl
    · exact back false
    · exact back true

theorem traceable : ∀ b i, i∈(j.picture.tile b).nums → j.Back (b,i) := by
  refine j.siteCases (R:=fun b => ∀ i, i∈(j.picture.tile b).nums → j.Back (b,i)) ?_ ?_ ?_ ?_
  · intro b a i h; rw [a] at h; contradiction
  · intro i h
    rw [j.atBase] at h
    have z : i<4 := by simp [Chart.nums,Blocks.first] at h; omega
    exact Or.inl ⟨⟨i,z⟩,.refl _ _⟩
  · intro v s k h
    rw [j.atNode] at h
    exact j.point_back v s h
  · intro e i p t k h
    rw [j.atRelay p t] at h
    exact j.relay_back p t h

theorem fibers : j.picture.develop.Fibers P Q (rest j.u) :=
  restore (j.sound j.paired) j.traceable (j.plain (j.sound j.paired))

def prepare (u : Enum W) {d : Digraph W} {a : RibbonLayout.Drawing W} {m : Int}
    (h : a.Valid d m) (o : a.RootOrder) : Job W :=
  ⟨u,d,a.double,2*m,h.double,o.double h,h.long⟩

def layout (u : Enum W) {d : Digraph W} {a : RibbonLayout.Drawing W} {m : Int}
    (h : a.Valid d m) (o : a.RootOrder) :=
  (prepare u h o).picture.develop

theorem compile (u : Enum W) {d : Digraph W} {a : RibbonLayout.Drawing W} {m : Int}
    (h : a.Valid d m) (o : a.RootOrder) :
    let b := layout u h o
    b.Verified (2*m) P Q ∧ b.Fibers P Q (rest u) ∧
    (∀ v, b.real v ↔ DirectedTRVB.real u v) ∧
    ∀ cost v, b.real v → Junction.within ((net u d true cost).legs v) (b.hub v).ids := by
  let r := prepare u h o
  exact ⟨(r.sound r.paired).verified,r.fibers,fun _ => Iff.rfl,r.legCover⟩

#print axioms traceable
#print axioms compile
end Tiles.Job

