-- SPDX-License-Identifier: MIT
-- 无重格集的容量界。删除证明只使用成员关系，不要求可判定相等。
import RibbonEnum
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace RibbonLayout.Drawing
open TileCharge DirectedTRVB DirectedTRVB.Cubic
variable {W A B : Type} {m : Int} {d : Digraph W} {a : Drawing W} {z : Cell}

theorem dropOne {x : A} {ys : List A} (hx : x ∈ ys) :
    ∃ zs : List A, zs.length+1=ys.length ∧ ∀ y∈ys, y≠x → y∈zs := by
  induction ys with
  | nil => cases hx
  | cons z ys ih =>
    rcases List.mem_cons.mp hx with rfl|inTail
    · exact ⟨ys,rfl,fun _ hy ne => (List.mem_cons.mp hy).resolve_left ne⟩
    obtain ⟨zs,hzs,keep⟩ := ih inTail
    refine ⟨z::zs,by simp [hzs],?_⟩
    intro y hy ne
    rcases List.mem_cons.mp hy with rfl|h
    · exact List.mem_cons_self _ _
    exact List.mem_cons_of_mem _ (keep _ h ne)

theorem within_count {xs ys : List A} (clean : Apart xs)
    (sub : ∀ x∈xs, x∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨noDup,rest⟩ := clean
    obtain ⟨zs,len,keep⟩ := dropOne (sub x (by simp))
    have small : ∀ y∈xs, y∈zs := by
      intro y hy
      exact keep _ (sub y (List.mem_cons_of_mem _ hy)) (fun e => noDup (e ▸ hy))
    have := ih rest small
    simp only [List.length_cons]
    omega

def indices : Nat → List Nat
  | 0 => []
  | n+1 => n::indices n

theorem indices_len (n : Nat) : (indices n).length=n := by
  induction n <;> simp_all [indices]

theorem indices_mem {i n : Nat} : i∈indices n ↔ i<n := by
  induction n with
  | zero => simp [indices]
  | succ n ih =>
    rw [indices,List.mem_cons,ih]
    omega

theorem indices_clean (n : Nat) : Apart (indices n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih => exact ⟨fun h => Nat.lt_irrefl n (indices_mem.mp h),ih⟩

def square (n : Nat) : List Cell :=
  gather (fun x : Nat => (indices n).map (fun y : Nat => ((x:Int),(y:Int)))) (indices n)

theorem square_len (n : Nat) : (square n).length=n*n := by
  unfold square
  rw [len_gather (n:=n) _ (fun x => by simp [indices_len]),indices_len]

theorem box_mem {p : Cell} (h : InBox m p) : p∈square m.toNat := by
  obtain ⟨hx,lx,hy,ly⟩ := h
  have em := Int.toNat_of_nonneg (show 0≤m by omega)
  have ex := Int.toNat_of_nonneg hx
  have ey := Int.toNat_of_nonneg hy
  unfold square
  apply mem_gather.mpr
  refine ⟨p.1.toNat,indices_mem.mpr (by omega),?_⟩
  apply List.mem_map.mpr
  exact ⟨p.2.toNat,indices_mem.mpr (by omega),Prod.ext ex ey⟩

theorem area_le {xs : List Cell} (clean : Apart xs)
    (bound : ∀ p∈xs, InBox m p) : xs.length≤m.toNat*m.toNat := by
  rw [← square_len]
  exact within_count clean (fun _ hp => box_mem (bound _ hp))

end RibbonLayout.Drawing
#print axioms RibbonLayout.Drawing.area_le
