-- SPDX-License-Identifier: MIT
-- 三部分严格分区。门、端口辐线位于第 31 行及以上，其余格在第 32 行及以下。
import MDCables
namespace MDGrid
open MDScene DirectedTRVB Rail
variable {T C : Type} [DecidableEq T] [DecidableEq C]
    (N : MDFlow.Net T C) {e f : Pin T C} {b d : Bool} {v : Spot}

theorem mem_rev {A : Type} {x : A} {l : List A} : x ∈ l.reverse ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.reverse_cons,mem_cat,ih,or_comm]

theorem fresh_rev {A : Type} {l : List A} (f : Fresh l) : Fresh l.reverse := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.reverse_cons]
    refine fresh_cat.mpr ⟨ih f.2,by simp [Fresh],?_⟩
    intro y m h
    have eq : y=x := by simpa using h
    subst y
    exact f.1 (mem_rev.mp m)

theorem no_mixing (a : v ∈ branch N e b) (m : below (side N) v) : False := by
  have hi := (branch_fit N a).2.2.2
  have lo := m.2
  omega

theorem cable_clean (e : Pin T C) : Fresh (cable N e).cells := by
  rw [cable_cells]
  refine fresh_cat.mpr ⟨branch_fresh N e true,fresh_cat.mpr
    ⟨strip_fresh N e,fresh_rev (branch_fresh N _ _),?_⟩,?_⟩
  · intro v m h
    exact no_mixing N (mem_rev.mp h) (strip_fit N m)
  intro v m h
  rcases mem_cat.mp h with k|k
  · exact no_mixing N m (strip_fit N k)
  exact Bool.noConfusion (branch_only N m (mem_rev.mp k)).2

theorem cable_mem : v ∈ (cable N e).cells ↔
    v ∈ branch N e true ∨ v ∈ strip N e ∨ v ∈ branch N (N.wire e) false := by
  rw [cable_cells,mem_cat,mem_cat,mem_rev]

theorem cable_only (m : v ∈ (cable N e).cells) (k : v ∈ (cable N f).cells) : e=f := by
  rcases (cable_mem N).mp m with a|a|a <;> rcases (cable_mem N).mp k with b|b|b
  · exact (branch_only N a b).1
  · exact False.elim (no_mixing N a (strip_fit N b))
  · exact Bool.noConfusion (branch_only N a b).2
  · exact False.elim (no_mixing N b (strip_fit N a))
  · exact strip_only N a b
  · exact False.elim (no_mixing N b (strip_fit N a))
  · exact Bool.noConfusion (branch_only N a b).2
  · exact False.elim (no_mixing N a (strip_fit N b))
  exact wire_inj N (branch_only N a b).1

theorem high_fit (m : 0≤v.1 ∧ v.1<17*(width N:Int) ∧ 0≤v.2 ∧ v.2≤31) :
    inside (side N) v := by unfold inside side; omega

theorem cable_inside (m : v ∈ (cable N e).cells) : inside (side N) v := by
  rcases (cable_mem N).mp m with a|a|a
  · exact high_fit N (branch_fit N a)
  · exact (strip_fit N a).1
  exact high_fit N (branch_fit N a)

def lowUnit : Option (Sum T C) → UnitId T C X
  | none => none
  | some (.inl t) => some (.inl t)
  | some (.inr c) => some (.inr (.inl c))

def highUnit (x : X) : UnitId T C X := some (.inr (.inr x))

abbrev Site := UnitId T C (Crossing N)

theorem unit_cases (g : Site N) (m : v ∈ interior N g) :
    (∃ h, g=lowUnit h ∧ v∈centerCells N h) ∨
      (∃ x, g=highUnit x ∧ v∈xcore N x) := by
  rcases g with _|(t|c|x)
  · exact .inl ⟨none,rfl,m⟩
  · exact .inl ⟨some (.inl t),rfl,m⟩
  · exact .inl ⟨some (.inr c),rfl,m⟩
  exact .inr ⟨x,rfl,m⟩

theorem body_inside (g : Site N) (m : v ∈ interior N g) : inside (side N) v := by
  rcases unit_cases N g m with ⟨_,_,k⟩|⟨_,_,k⟩
  · exact high_fit N (center_fit N k)
  exact (core_below N k).1

theorem no_center {a : Option (Sum T C)} (m : v ∈ centerCells N a)
    (k : below (side N) v) : False := by
  have hi := (center_fit N m).2.2.2
  have lo := k.2
  omega

theorem body_only (g h : Site N) (a : v ∈ interior N g) (b : v ∈ interior N h) : g=h := by
  rcases unit_cases N g a with ⟨x,rfl,m⟩|⟨x,rfl,m⟩ <;>
    rcases unit_cases N h b with ⟨y,rfl,n⟩|⟨y,rfl,n⟩
  · exact congrArg lowUnit (center_only N m n)
  · exact False.elim (no_center N m (core_below N n))
  · exact False.elim (no_center N n (core_below N m))
  exact congrArg highUnit (core_same N m n)

theorem cable_clear (g : Site N) (m : v ∈ (cable N e).cells) (h : v ∈ interior N g) :
    False := by
  rcases unit_cases N g h with ⟨_,_,n⟩ | ⟨_,_,n⟩ <;> rcases (cable_mem N).mp m with a|a|a
  · exact branch_clear N a n
  · exact no_center N n (strip_fit N a)
  · exact branch_clear N a n
  · exact no_mixing N a (core_below N n)
  · obtain ⟨_,_,_,t⟩ := (strip_mem N).mp a
    exact lay_avoid N t n
  exact no_mixing N a (core_below N n)

theorem sound : Sound N (cable N) :=
  ⟨cable_start N,cable_stop N,cable_linked N,cable_clean N,
    fun _ _ _ => cable_only N,fun _ _ => cable_inside N,fun _ g _ => cable_clear N g,
    fun g _ => body_inside N g,fun g h _ => body_only N g h,cable_cover N⟩

def split : Split N.wire (Crossing N) := (sound N).splitting
def layout : Layout (split N) := (sound N).draw

theorem ready : Ready (layout N) := (sound N).ready

theorem size : (layout N).n = 136*(N.taps.seq.length + N.clocks.seq.length)+123 := by
  change side N = _
  unfold side width gates
  omega

end MDGrid
#print axioms MDGrid.split
#print axioms MDGrid.layout
#print axioms MDGrid.ready
#print axioms MDGrid.size

