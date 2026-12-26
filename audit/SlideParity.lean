-- SPDX-License-Identifier: MIT
-- 角格回路不能只交换一对牌。另给定 N 个已归位点时构造 n²−N 的支撑覆盖。
import SlideSign
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace SlideCore.Finishing
open Lane
variable {n k N : Nat} {B A : Board} {x y a b z : Cell} {L : List Cell}

def horizontal (r : Nat) : Nat → List Cell
  | 0 => []
  | c+1 => (r,c)::horizontal r c
def area (n : Nat) : Nat → List Cell
  | 0 => []
  | r+1 => horizontal r n ++ area n r

@[simp] theorem hlen (r c : Nat) : (horizontal r c).length=c := by
  induction c <;> simp_all [horizontal]
@[simp] theorem alen (n r : Nat) : (area n r).length=n*r := by
  induction r <;> simp_all [area,Nat.mul_succ,Nat.add_comm]

theorem memcat {T : Type} (x : T) (a b : List T) : x∈a++b ↔ x∈a ∨ x∈b := by
  induction a with
  | nil => simp
  | cons l a ih => simp [ih,or_assoc]
theorem hmem (x : Cell) (r c : Nat) : x∈horizontal r c ↔ x.1=r ∧ x.2<c := by
  obtain ⟨i,j⟩ := x
  induction c with
  | zero => simp [horizontal,Nat.not_lt_zero]
  | succ c ih =>
    simp only [horizontal,List.mem_cons,Prod.mk.injEq,ih]
    omega
theorem amem (x : Cell) (n r : Nat) : x∈area n r ↔ x.1<r ∧ x.2<n := by
  induction r with
  | zero => simp [area,Nat.not_lt_zero]
  | succ r ih => rw [area,memcat,hmem,ih]; omega

def painted (n : Nat) (B : Board) (a : Cell) :=
  if color a=0 then sign (area n n) B else !(sign (area n n) B)

theorem on_all (h : Closed n B) : On (area n n) B :=
  fun x e => (amem x _ _).mpr (h x e)
theorem painted_step (hi : Inj B) (cl : Closed n B) (hx : inside n x) (hy : inside n y)
    (d : dist x y=1) : painted n (swap x y B) y=painted n B x := by
  have ne : x≠y := by intro e; subst x; simp [dist] at d
  have a : B x∈area n n := (amem _ _ _).mpr (hi.image cl x hx)
  have b : B y∈area n n := (amem _ _ _).mpr (hi.image cl y hy)
  have flip := sign_flip hi (on_all cl) a b (fun h => ne (hi h))
  have cx := color_lt x
  have cy := color_lt y
  have diff : color x≠color y := by
    intro e
    have z := (same_iff x y).mpr e
    simp [sameColor,d] at z
  unfold painted
  rw [at_input hi,flip]
  by_cases e : color x=0
  · simp [e,show color y≠0 by omega]
  simp [e,show color y=0 by omega]

theorem painted_run (h : Run n A B a b k) (i : Inj A) (c : Closed n A) :
    painted n A a=painted n B b := by
  induction h with
  | stop => rfl
  | @step A B x y z _ hx hy e _ ih =>
    rw [← painted_step i c hx hy e]
    exact ih (i.swap x y) (c.swap hx hy)

theorem no_single (hx : inside n x) (hy : inside n y) (e : x≠y)
    (h : Run n (swap x y id) id a a k) : False := by
  have i : Inj id := fun {_ _} e => e
  have c : Closed n id := fun _ e => False.elim (e rfl)
  have inv := painted_run h (i.swap x y) (c.swap hx hy)
  have flip := sign_flip i (on_all c) ((amem x n n).mpr hx) ((amem y n n).mpr hy) e
  unfold painted at inv
  rw [at_input i] at inv
  change sign (area n n) (rename x y id)=!sign (area n n) id at flip
  change (if color a=0 then sign (area n n) (rename x y id) else !sign (area n n) (rename x y id))=
    (if color a=0 then sign (area n n) id else !sign (area n n) id) at inv
  rw [flip] at inv
  cases f : sign (area n n) id <;> rw [f] at inv <;> split at inv <;> contradiction

-- 从覆盖清单中删去一个指定位置的所有副本。不依赖原清单无重。
def dropCell (x : Cell) (L : List Cell) := L.filter (fun y => decide (y≠x))
theorem drop_mem : y∈dropCell x L ↔ y∈L ∧ y≠x := by simp only [dropCell,List.mem_filter,decide_eq_true_eq]
theorem drop_len (x : Cell) (L : List Cell) :
    (dropCell x L).length≤L.length ∧ (x∈L → (dropCell x L).length<L.length) := by
  induction L with
  | nil => simp [dropCell]
  | cons y L ih =>
    by_cases e : y=x
    · subst y
      have z : dropCell x (x::L)=dropCell x L := by simp [dropCell]
      rw [z,List.length_cons]; exact ⟨by omega,fun _ => by omega⟩
    have z : dropCell x (y::L)=y::dropCell x L := by simp [dropCell,e]
    rw [z,List.length_cons,List.length_cons]
    exact ⟨by omega,fun h => Nat.succ_lt_succ (ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm e)))⟩

theorem residual (f : Nat → Cell) (ok : ∀ i, i<N → inside n (f i) ∧ A (f i)=f i)
    (inj : ∀ i j, i<N → j<N → f i=f j → i=j) :
    ∃ L : List Cell, L.length+N≤n*n ∧ ∀ x, inside n x → x∉L → ∃ i, i<N ∧ f i=x := by
  induction N with
  | zero =>
    exact ⟨area n n,by simp,fun x h e => False.elim (e ((amem _ _ _).mpr h))⟩
  | succ N ih =>
    obtain ⟨L,sz,rem⟩ := ih (fun i h => ok i (by omega)) (fun i j h g => inj i j (by omega) (by omega))
    have mem : f N ∈ L := by
      apply Classical.byContradiction; intro h
      obtain ⟨i,u,v⟩ := rem _ (ok N (by omega)).1 h
      have := inj i N (by omega) (by omega) v; omega
    have z := (drop_len (f N) L).2 mem
    refine ⟨dropCell (f N) L,by omega,?_⟩
    intro x hx d
    by_cases e : x=f N
    · exact ⟨N,by omega,e.symm⟩
    obtain ⟨i,u,v⟩ := rem x hx (fun y => d (drop_mem.mpr ⟨y,e⟩))
    exact ⟨i,by omega,v⟩

end SlideCore.Finishing
#print axioms SlideCore.Finishing.no_single
#print axioms SlideCore.Finishing.residual
