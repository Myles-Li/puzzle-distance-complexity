-- SPDX-License-Identifier: MIT
-- 用粗格无向边的布尔查询直接产生实盘和任意给定选树的真滑步表。
-- 只扫描 [0, n/L] 这段粗格坐标。交口由同点的东向、南向异号边识别。
import RouteCode

namespace Upper.Forge
open TileCharge Coarse
open Grid (Kit)

abbrev Lookup := Cell → Cell → Nat → Bool

def Correct (r : Kit) (f : Lookup) := ∀ p q j, f p q j = true ↔ r.drawing.At p q j

namespace Survey

def spanOf (r : Kit) (n : Nat) := ((n : Int) / r.size.L).toNat + 1

def candidates (d : Nat) :=
  (cells d).map (fun p => Segment.mk p false) ++ (cells d).map (fun p => Segment.mk p true)

def junction (ids : List Nat) (f : Lookup) (p : Cell) :=
  decide (p ≠ source) && ids.any (fun j =>
    f p (eastOf p) j && ids.any (fun k => decide (j ≠ k) && f p (southOf p) k))

def scan (r : Kit) (n : Nat) (f : Lookup) : Survey :=
  let d := spanOf r n
  ⟨fun j => (candidates d).filter (fun e => f e.low e.high j),
    (cells d).filter (junction r.ids f)⟩

variable {r : Kit} {n d j : Nat} {f : Lookup} {p : Cell} {e : Segment}

theorem span_small (r : Kit) (n : Nat) : spanOf r n ≤ n+1 := by
  have := Int.ediv_le_self (a := (n:Int)) r.size.L (by omega)
  have cast := Int.toNat_of_nonneg (Int.ediv_nonneg (a := (n:Int)) (by omega) (Int.le_of_lt r.size.positive))
  unfold spanOf
  omega

theorem inside (h : Spec r n) (active : e.Used r j) : On (spanOf r n) e.low := by
  obtain ⟨x,y,right,bottom⟩ := h.inside _ _ active
  have pos := r.size.positive
  have small (q t : Int) (le : q ≤ t) (lt : r.size.row t + 16 < n) :
      q < (spanOf r n : Int) := by
    have a := Int.mul_le_mul_of_nonneg_left le (Int.le_of_lt pos)
    have b : q ≤ (n : Int) / r.size.L := by
      rw [Int.le_ediv_iff_mul_le pos,Int.mul_comm]
      unfold Grid.Scale.row at lt
      omega
    have cast := Int.toNat_of_nonneg (Int.ediv_nonneg (a := (n:Int)) (by omega) (Int.le_of_lt pos))
    unfold spanOf
    omega
  have ab : e.low.1 ≤ e.high.1 ∧ e.low.2 ≤ e.high.2 := by
    rcases e with ⟨p,i⟩
    cases i <;> simp [Segment.high,Grid.ahead,eastOf,southOf] <;> omega
  exact on_iff.mpr ⟨x,small _ _ ab.1 right,y,small _ _ ab.2 bottom⟩

theorem enrolled (hp : On d e.low) : e ∈ candidates d := by
  have mem := cells_cover hp
  rcases e with ⟨p,i⟩
  cases i
  · exact mem_cat.mpr (.inl (List.mem_map.mpr ⟨p,mem,rfl⟩))
  exact mem_cat.mpr (.inr (List.mem_map.mpr ⟨p,mem,rfl⟩))

theorem east_south (h : Spec r n) (names : Named r)
    (hub : Grid.JunctionAt r.drawing p) :
    p ≠ source ∧ ∃ j ∈ r.ids, r.drawing.At p (eastOf p) j ∧
      ∃ k ∈ r.ids, j ≠ k ∧ r.drawing.At p (southOf p) k := by
  obtain ⟨v,hv,rfl⟩ := hub
  let t := r.drawing.fork v
  have listed (j : Nat) (mem : j ∈ t.ids) := names v hv _ ((h.drawing.list _ hv _).mpr mem)
  have distinct : Junction.distinct t.ids := h.drawing.ids v hv
  refine ⟨(h.drawing.off v hv).1,t.e,listed _ (by simp [Fork.ids]),
    h.actual v hv _ _ (.inr (.inl ⟨rfl,rfl⟩)),t.s,listed _ (by simp [Fork.ids]),?_,
    h.actual v hv _ _ (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩
  exact fun eq => distinct.2.1 (by simp [eq])

theorem scan_ok (h : Spec r n) (names : Named r) (ok : Correct r f) : (scan r n f).Ok r := by
  unfold Correct at ok
  constructor
  · intro j _ e
    simp only [scan,List.mem_filter,ok]
    exact ⟨fun t => t.2,fun t => ⟨enrolled (inside h t),t⟩⟩
  intro p
  simp only [scan,junction,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true,ok]
  constructor
  · rintro ⟨_,out,j,_,east,k,_,diff,south⟩
    exact (h.drawing.meet _ _ _ _ _ east south diff).resolve_left out
  intro hub
  obtain ⟨out,j,id,east,more⟩ := east_south h names hub
  have here := inside (e := ⟨p,false⟩) h east
  exact ⟨cells_cover here,out,j,id,east,more⟩

#print axioms span_small
#print axioms scan_ok

theorem filter_size {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [List.filter]
    split <;> simp only [List.length_cons] <;> omega

theorem cells_size (d : Nat) : (cells d).length = d*d := by
  have row (x : Int) (n : Nat) : (cellsRow x n).length = n := by
    induction n with
    | zero => rfl
    | succ k ih => simp [cellsRow,ih]
  suffices grid : ∀ k, (cellsGrid d k).length = d*k from grid d
  intro k
  induction k with
  | zero => simp [cellsGrid]
  | succ k ih =>
    rw [cellsGrid,List.length_append,row,ih,Nat.mul_succ,Nat.add_comm]

theorem candidates_size (d : Nat) : (candidates d).length = 2*(d*d) := by
  rw [candidates,List.length_append,List.length_map,List.length_map,cells_size]
  omega

theorem scan_size (r : Kit) (n : Nat) (f : Lookup) (j : Nat) :
    let d := spanOf r n
    ((scan r n f).edges j).length ≤ 2*(d*d) ∧ (scan r n f).vertices.length ≤ d*d := by
  dsimp only [scan]
  constructor
  · exact Nat.le_trans (filter_size _ _) (Nat.le_of_eq (candidates_size _))
  exact Nat.le_trans (filter_size _ _) (Nat.le_of_eq (cells_size _))

theorem site_count (h : Spec r n) (names : Named r) (ok : Correct r f) (j : Nat) (b i : Bool) :
    let d := spanOf r n
    ((scan r n f).sites r j b i).length ≤ 2*(d*d)*n :=
  Nat.le_trans ((scan_ok h names ok).sites_bound h j b i)
    (Nat.mul_le_mul_right _ (scan_size _ _ _ _).1)

#print axioms scan_size
#print axioms site_count

-- MARKER
end Survey

def install (r : Kit) (n : Nat) (f : Lookup)
    (h : Spec r n) (names : Named r) (ok : Correct r f) : Factory r :=
  Survey.produce (Survey.scan_ok h names ok) h

#print axioms install

end Upper.Forge
