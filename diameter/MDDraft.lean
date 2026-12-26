-- SPDX-License-Identifier: MIT
-- 从完整原线生成 MDScene.Split 和 MDScene.Layout。原线上的点保持逐格一致。
import MDCross
import MDHeads
import MDAligned
namespace MDGrid
open MDScene DirectedTRVB Rope
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
abbrev WidePin := Wide T C (Crossing N)

def home : WidePin N → Pin T C
  | none => none
  | some (.inl i) => some i
  | some (.inr z) => source N z

theorem home_low (e : Pin T C) : home N (low e) = e := by cases e <;> rfl
theorem home_high (z) : home N (cross z) = source N z := rfl

def socket := plug N (nose N)
def interior := core N (centerCells N)
theorem socket_low (e : Pin T C) (b : Bool) : socket N (low e) b = nose N e b :=
  by cases e <;> rfl

def Plans := Pin T C → Rope (Crossing N)

structure Sound (p : Plans N) : Prop where
  start : ∀ e, (p e).start=nose N e true
  stop : ∀ e, (p e).stop=nose N (N.wire e) false
  linked : ∀ e, Linked (xport N) (p e)
  fresh : ∀ e, Fresh (p e).cells
  only : ∀ e f c, c∈(p e).cells → c∈(p f).cells → e=f
  fit : ∀ e c, c∈(p e).cells → inside (side N) c
  clear : ∀ e g c, c∈(p e).cells → c∈interior N g → False
  box : ∀ g c, c∈interior N g → inside (side N) c
  apart : ∀ g h c, c∈interior N g → c∈interior N h → g=h
  cover : ∀ z, z∈(p (source N z)).marks

def records (p : Plans N) : Target T C (Crossing N) :=
  fun j =>
    let e := home N j
    seek (low (N.wire e)) (low e) (p e) j

namespace Sound
variable {N} {p : Plans N} (a : Sound N p)

theorem marked {e i} (m : i ∈ (p e).marks) : source N i=e :=
  a.only _ _ _ ((a.linked _).enters (a.cover i)) ((a.linked _).enters m)

theorem begins {e} (i) : i ∈ starts (low e) (p e) ↔ home N i = e := by
  constructor
  · intro m
    rcases List.mem_cons.mp m with rfl|m
    · exact home_low N e
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact a.marked mz
  intro eq
  subst e
  rcases i with _|(v|z)
  · exact List.mem_cons.mpr (.inl rfl)
  · exact List.mem_cons.mpr (.inl rfl)
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,a.cover z,rfl⟩)

theorem agree (e) : Aligned (records N p) (low (N.wire e)) (low e) (p e) := by
  apply aligned_seek ((a.linked _).clean (a.fresh e)) (low_absent _ _)
  intro i m
  simp only [records,(a.begins i).mp m]

theorem issue (i) : i ∈ starts (low (home N i)) (p (home N i)) :=
  (a.begins i).mpr rfl

theorem pieces (i) :
    let b := (records N p i).1
    b.start=socket N i true ∧ b.stop=socket N (records N p i).2 false ∧ b.valid := by
  apply (a.agree _).endpoints (socket N) (fun _ _ => rfl) (a.linked _) _ _ (a.issue i)
  · rw [socket_low,a.start]
  rw [socket_low,a.stop]

def previous (N : MDFlow.Net T C) : WidePin N → Pin T C
  | none => N.reverse none
  | some (.inl v) => N.reverse (some v)
  | some (.inr z) => source N z

theorem ends_at {e} (i : WidePin N) :
    i ∈ ends (low (N.wire e)) (p e) ↔ previous N i=e := by
  constructor
  · intro m
    rcases mem_cat.mp m with m|m
    · obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      exact a.marked mz
    have eq : i = low (N.wire e) := by simpa using m
    rw [eq]
    have pr (j : Pin T C) : previous N (low j) = N.reverse j := by cases j <;> rfl
    rw [pr,N.left]
  intro h
  subst e
  apply mem_cat.mpr
  rcases i with _|(v|z)
  · right
    change none ∈ [low (X:=Crossing N) (N.wire (N.reverse none))]
    rw [N.right]; simp [low]
  · right
    change low (X:=Crossing N) (some v) ∈ [low (N.wire (N.reverse (some v)))]
    rw [N.right]; simp
  exact .inl (List.mem_map.mpr ⟨z,a.cover z,rfl⟩)

theorem permutation : Permutes (fun i => (records N p i).2) := by
  constructor
  · intro i j h
    have mi := a.issue i
    have mj := a.issue j
    have t := (a.ends_at _).mp ((a.agree _).part mi).2.2
    dsimp only at h
    rw [h] at t
    have e := t.symm.trans ((a.ends_at _).mp ((a.agree _).part mj).2.2)
    rw [e] at mi
    exact (a.agree _).unique ((a.linked _).clean (a.fresh _)) (low_absent _ _) mi mj h
  intro i
  exact (a.agree _).surj ((a.ends_at _).mpr rfl)

def splitting : Split N.wire (Crossing N) where
  next i := (records N p i).2
  via e := (p e).marks
  bij := a.permutation
  line e := (a.agree e).chain
  fresh e := (a.linked e).clean (a.fresh e)
  cover z := ⟨_,a.cover z⟩
  unique _ _ _ m n := (a.marked m).symm.trans (a.marked n)

def draw : Layout a.splitting where
  n := side N
  inp i := socket N i false
  outp i := socket N i true
  core := interior N
  mid i := (records N p i).1.mid

theorem as_part (i) : a.draw.track i = (records N p i).1.cells := by
  have e := a.pieces i
  change socket N i true :: ((records N p i).1.mid ++ [socket N (records N p i).2 false]) = _
  rw [← e.1,← e.2.1]
  rfl

theorem in_line {i c} (m : c ∈ a.draw.track i) : c ∈ (p (home N i)).cells := by
  rw [a.as_part i] at m
  exact ((a.agree _).part (a.issue i)).1 _ m

theorem ready : Ready a.draw := by
  refine ⟨?_,?_,fun i c m => a.fit _ c (a.in_line m),?_,
    fun i g c m => a.clear _ g c (a.in_line m),a.box,a.apart⟩
  · intro i
    have e := a.pieces i
    change chain adj (socket N i true) (records N p i).1.mid (socket N (records N p i).2 false)
    rw [← e.1,← e.2.1]
    exact e.2.2
  · intro i
    rw [a.as_part]
    exact ((a.agree _).part (a.issue i)).2.1 (a.fresh _)
  intro i j c m n
  have eq := a.only _ _ _ (a.in_line m) (a.in_line n)
  have mi := a.issue i
  rw [eq] at mi
  rw [a.as_part] at m n
  exact (a.agree _).disjoint (a.fresh _) mi (a.issue j) c m n

end Sound
end MDGrid
#print axioms MDGrid.Sound.ready

