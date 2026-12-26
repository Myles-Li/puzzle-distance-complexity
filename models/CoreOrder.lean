-- SPDX-License-Identifier: MIT
-- 每轴每箱取偏移 11..k-1。保留的格子给出核心访问顺序，误差由闭环接续和删点支付。
import models.Tour
namespace Freight
open SlideCore SharedLine SharedGrid

variable {n k N i j : Nat} {A : Board} {F : Nat → Cell}

def width (k : Nat) := k*(k-11)
def embed (k i : Nat) := block k (i/(k-11)) (i%(k-11)+11)
def grid (k i : Nat) : Cell :=
  (embed k (square (width k) i).1,embed k (square (width k) i).2)

theorem small_mod (hk : 13 ≤ k) (i : Nat) : i%(k-11)+11 < k := by
  have := Nat.mod_lt i (by omega : 0<k-11); omega

theorem embed_ok (hk : 13 ≤ k) (hi : i < width k) :
    embed k i < k*k ∧ 11 ≤ embed k i % k := by
  have h := (Nat.div_lt_iff_lt_mul (by omega : 0<k-11)).mpr hi
  exact ⟨bgrow h (small_mod hk i),by rw [embed,bmod (small_mod hk i)]; omega⟩

theorem embed_sep (hk : 13 ≤ k) (e : embed k i=embed k j) : i=j := by
  have d := congrArg (· / k) e
  have m := congrArg (· % k) e
  simp only [embed,bdiv (small_mod hk i),bdiv (small_mod hk j)] at d
  simp only [embed,bmod (small_mod hk i),bmod (small_mod hk j)] at m
  have eq := Nat.div_add_mod i (k-11)
  rw [d,show i%(k-11)=j%(k-11) by omega,Nat.div_add_mod] at eq
  exact eq.symm

theorem grid_ok (hk : 13 ≤ k) (hi : i < width k * width k) : Core k (grid k i) := by
  have h := square_inside hi
  have a := embed_ok hk h.1
  have b := embed_ok hk h.2
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem grid_sep (hk : 13 ≤ k) : Sep (width k * width k) (grid k) := by
  intro i j hi hj eq
  exact square_sep _ _ _ hi hj
    (Prod.ext (embed_sep hk (congrArg Prod.fst eq)) (embed_sep hk (congrArg Prod.snd eq)))

structure Scale (n k : Nat) : Prop where
  lo : 13 ≤ k
  fit : k*k ≤ n
  ceil : n < (k+1)*(k+1)

theorem Scale.kpos (h : Scale n k) : 1≤k := Nat.le_trans (by decide : 1≤13) h.lo
theorem Scale.size (h : Scale n k) : k≤n :=
  Nat.le_trans (Nat.le_mul_of_pos_left k h.kpos) h.fit
theorem Scale.npos (h : Scale n k) : 1≤n := Nat.le_trans h.kpos h.size
theorem Scale.nk (h : Scale n k) : n≤n*k := Nat.le_mul_of_pos_right n h.kpos
theorem Scale.square (h : Scale n k) : n*n≤n*n*k := Nat.le_mul_of_pos_right _ h.kpos
theorem Scale.rate (h : Scale n k) : n≤n*n*k :=
  Nat.le_trans (Nat.le_mul_of_pos_left n h.npos) h.square

theorem grid_area (h : Scale n k) : n*n ≤ width k * width k + 28*(n*k) := by
  have lo := h.lo
  have bound := h.ceil
  simp only [Nat.succ_mul,Nat.mul_succ] at bound
  have w : width k + 11*k = k*k := by
    unfold width
    rw [Nat.mul_comm 11,← Nat.mul_add,show k-11+11=k by omega]
  have fit := h.fit
  have d : n ≤ width k + 14*k := by omega
  have r := Nat.mul_le_mul_left n d
  rw [Nat.mul_add,Nat.mul_left_comm n 14] at r
  have s := Nat.mul_le_mul_left (width k) d
  rw [Nat.mul_add,Nat.mul_left_comm (width k) 14,Nat.mul_comm (width k) n] at s
  have u := Nat.mul_le_mul_right k (show width k ≤ n by omega)
  omega

def mass (n : Nat) (A : Board) := Whole n (fun p => dist p (A p))
def travel (N : Nat) (F : Nat → Cell) := total N (fun j => dist (F (j+1)) (F j))

structure Route (n k : Nat) (A : Board) (N : Nat) (F : Nat → Cell) : Prop where
  visits : Visits k N F
  start : F 0=angle k
  size : N ≤ n*n
  lost : n*n-N ≤ 29*(n*k)
  detour : charge A N F ≤ 62*(n*n*k)

theorem routes (s : Scale n k) (a : IsBoard n A) : ∃ N F, Route n k A N F := by
  have first := corner_core s.lo
  obtain ⟨M,G,len,start,d,ok,cover,cost⟩ := tour a (first.valid s.fit)
  obtain ⟨N,F,le,root,sep,core,cov,price⟩ :=
    compress (F:=G) (Core k) (by rw [start]; exact first) ok d A
  have area : width k * width k ≤ N+1 := by
    apply inc_card (grid_sep s.lo)
    intro i hi
    have h := grid_ok s.lo hi
    exact (cov _).mpr ⟨cover _ (h.valid s.fit),h⟩
  have u := grid_area s
  have p := s.npos
  have nk := s.nk
  have losses : n*n-N ≤ 29*(n*k) := by omega
  refine ⟨N,F,⟨fun i hi => core i (by omega),fun i j hi hj => sep i j (by omega) (by omega)⟩,root.trans start,by omega,losses,?_⟩
  have deficit := Nat.mul_le_mul_left n (show M-N ≤ 29*(n*k) from by omega)
  rw [Nat.mul_left_comm n 29,← Nat.mul_assoc n n k] at deficit
  rw [Nat.mul_assoc 2 n] at price
  have sn := s.square
  have rt := s.rate
  omega

theorem Route.shifted (r : Route n k A N F) (s : Scale n k) :
    Homes n k N (F 0) (fun i => F (i+1)) := by
  have c := r.visits.core
  have d := r.visits.distinct
  refine ⟨fun i h => (c _ h).valid s.fit,fun i h => (c _ h).safe,?_,?_⟩
  · intro i hi e
    have := d (i+1) 0 hi (by omega) e
    omega
  · intro i j hi hj e
    have := d (i+1) (j+1) hi hj e
    omega

theorem Route.kept (r : Route n k A N F) (s : Scale n k) :
    Homes n k N (F N) F := by
  have c := r.visits.core
  have d := r.visits.distinct
  refine ⟨fun i h => (c i (by omega)).valid s.fit,fun i h => (c i (by omega)).safe,?_,?_⟩
  · intro i hi e
    have := d i N (by omega) (Nat.le_refl _) e
    omega
  · intro i j hi hj e
    exact d i j (by omega) (by omega) e

theorem Route.bound (r : Route n k A N F) (s : Scale n k) :
    travel N F ≤ mass n A + 62*(n*n*k) := by
  have h := r.shifted s
  have lo := below_whole h.distinct h.inside (fun x => dist x (A x))
  have e := total_mono N (f:=fun i => dist (F (i+1)) (F i))
    (g:=fun i => dist (F (i+1)) (A (F (i+1))) + dist (A (F (i+1))) (F i))
    (fun i _ => tri _ _ _)
  rw [total_add] at e
  exact Nat.le_trans e (Nat.add_le_add lo r.detour)

#print axioms routes
#print axioms Route.bound
end Freight


