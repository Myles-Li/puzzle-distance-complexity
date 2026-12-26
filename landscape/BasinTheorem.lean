/-
SPDX-License-Identifier: MIT
固定行序目标，全部规模。对同一个起点，任何曼哈顿下降次序都不能到达目标，
且有阶乘个线性高度隔开的严格局部极小盘。附可采纳的一致行计数估价。
-/
import BasinGreedy
open ClearRows Parking OptimalSearch Belt.Reversed Geo.Nest OptimalSearch.Sliding.Hard
namespace Geo.Basin
set_option maxHeartbeats 1200000
variable {n q b : Nat}

def Family (n R d N : Nat) :=
  ∃ S : Normal n, Arrive n (rowGoal n) S ∧ Stuck n R S ∧
    ∃ Y : Fin N → Normal n, (∀ i j, Y i=Y j → i=j) ∧
      (∀ i, Trap n R d S (Y i)) ∧
      ∀ i j, i≠j → Separated n R (Y i) (Y j)

theorem family (two : 2≤q) (fit : 256*q≤n)
    (below : 1≤b) (room : edge (b+q)<n) :
    Family n (8*b-1) (depth q) (multiplicity q) := by
  obtain ⟨S,start,blank,⟨t,safe,eq⟩,Y,inj,reach⟩ := protected_origin two fit room
  have long := depth_long two
  have other : S.2≠(1,1) := by rw [blank]; simp
  have size : 8*b<n := by unfold edge at room; omega
  have safe' : Protected ((↑(8*b:Nat):Int)+1) t := by
    rw [show ((↑(8*b:Nat):Int)+1)=edge b by unfold edge; omega]
    exact safe
  obtain ⟨i,h⟩ := at_start (by omega) size safe' (edge (b+q),3)
  rw [←eq] at h
  refine ⟨S,start,h.stuck (by omega) size,Y,inj,?_,?_⟩
  · intro j
    obtain ⟨ok,clear,score,_,path⟩ := reach j
    exact trap (by omega) start other ok clear (by omega) score path
  intro j k ne
  exact separate (reach j).1 (reach k).1 (reach j).2.1 (reach k).2.1
    (fun e => ne (inj j k e))

theorem fixed_landscape (big : 512≤n) :
    let q := n/256
    let N := multiplicity q
    let R := barrier n
    0<N ∧ 2^(inputBits n)≤N^6193152 ∧ 15*n≤16*R ∧
    Admissible (RealEdge n) (bonus n) 1 (rowGoal n) ∧
    (∀ x, score n x≤bonus n x) ∧
    (∀ x y, RealEdge n x y → bonus n x≤bonus n y+1) ∧
    Family n R (q*q*(4*q+2)) N := by
  have two : 2≤n/256 := by omega
  have fit : 256*(n/256)≤n := by omega
  have below : 1≤buffer n := by unfold buffer; omega
  have room : edge (buffer n+n/256)<(n:Int) := by unfold edge buffer; omega
  have large : 15*n≤16*barrier n := by unfold barrier buffer; omega
  exact ⟨positive _,bit_growth big,large,admissible_bonus n,bonus_gain n,
    fun _ _ => bonus_consistent,family two fit below room⟩

#print axioms fixed_landscape
#print axioms family
end Geo.Basin
