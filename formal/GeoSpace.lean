-- SPDX-License-Identifier: MIT
-- 把空格和各数字所在位置写成位串的整数值。未对列举次序作假设。
import GeoJoint
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard
namespace Geo.Serial
variable {n b : Nat} {x y : XY} {u v : Normal n}

theorem separated {a c d e : Nat} (ha : a<b) (hd : d<b)
    (eq : a+b*c=d+b*e) : a=d ∧ c=e := by
  have eq' : c=e := by
    by_cases h : c<e
    · have m := Nat.mul_le_mul_left b h
      rw [Nat.mul_succ] at m
      omega
    by_cases g : e<c
    · have m := Nat.mul_le_mul_left b g
      rw [Nat.mul_succ] at m
      omega
    omega
  subst e
  exact ⟨by omega,rfl⟩

def loc (n : Nat) (z : XY) := (z.2-1).toNat+n*(z.1-1).toNat

theorem loc_ok (h : InBoard n x) : loc n x<n*n := by
  unfold InBoard at h
  have a1 := Int.toNat_of_nonneg (show 0≤x.1-1 by omega)
  have a2 := Int.toNat_of_nonneg (show 0≤x.2-1 by omega)
  have a : (x.1-1).toNat+1≤n := by omega
  have m := Nat.mul_le_mul_left n a
  rw [Nat.mul_succ] at m
  unfold loc
  omega

theorem loc_unique (h : InBoard n x) (k : InBoard n y)
    (eq : loc n x=loc n y) : x=y := by
  unfold InBoard at h k
  have a1 := Int.toNat_of_nonneg (show 0≤x.1-1 by omega)
  have a2 := Int.toNat_of_nonneg (show 0≤x.2-1 by omega)
  have b1 := Int.toNat_of_nonneg (show 0≤y.1-1 by omega)
  have b2 := Int.toNat_of_nonneg (show 0≤y.2-1 by omega)
  unfold loc at eq
  obtain ⟨r,s⟩ := separated (by omega) (by omega) eq
  apply Prod.ext <;> omega

def digits (n : Nat) (w : Normal n) := w.2::(labels n).map w.1

def number (n : Nat) : List XY → Nat
  | [] => 0
  | p::t => loc n p+(n*n)*number n t

theorem inside (ok : Filled n u) : ∀ p, p∈digits n u → InBoard n p := by
  intro p h
  rcases List.mem_cons.mp h with he|hm
  · exact he.symm ▸ ok.1.blank
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  exact ok.1.labeled i

theorem count (two : 2≤n) (u : Normal n) : (digits n u).length=n*n := by
  simp only [digits,List.length_cons,List.length_map, labels,Belt.index_size]
  have := Nat.le_mul_of_pos_right n (show 0<n by omega)
  omega

theorem num_lt {l : List XY} (ok : ∀ p, p∈l → InBoard n p) :
    number n l<(n*n)^l.length := by
  induction l with
  | nil => simp [number]
  | cons p t ih =>
    have a := loc_ok (ok p (by simp))
    have r := ih (fun z h => ok z (by simp [h]))
    have b := Nat.mul_le_mul_left (n*n) r
    rw [Nat.mul_succ] at b
    rw [number,List.length_cons,Nat.pow_succ,Nat.mul_comm ((n*n)^t.length)]
    omega

theorem num_inj {l r : List XY} (ok : ∀ p, p∈l → InBoard n p)
    (ok' : ∀ p, p∈r → InBoard n p)
    (len : l.length=r.length) (eq : number n l=number n r) : l=r := by
  induction l generalizing r with
  | nil => cases r <;> simp_all
  | cons x t ih =>
    cases r with
    | nil => simp at len
    | cons y s =>
      have a := ok x (by simp)
      have b := ok' y (by simp)
      rw [number,number] at eq
      obtain ⟨e,f⟩ := separated (loc_ok a) (loc_ok b) eq
      have al := loc_unique a b e
      have bl := ih (r:=s) (fun z h => ok _ (by simp [h]))
        (fun z h => ok' _ (by simp [h])) (by simpa using len) f
      rw [al,bl]

theorem extract {A : Type} (f g : A → XY) (l : List A) (h : l.map f=l.map g) :
    ∀ i, i∈l → f i=g i := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    intro i hi
    rcases List.mem_cons.mp hi with e|m
    · rw [e,h.1]
    exact ih h.2 i m

def pack (n : Nat) (w : Normal n) := number n (digits n w)

theorem bounded (two : 2≤n) (ok : Filled n u) :
    pack n u<2^(inputBits n) := by
  have a := num_lt (inside ok)
  rw [count two] at a
  rw [inputBits,Nat.pow_mul]
  exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_left (width_exact two).1 (n*n))

theorem injective (two : 2≤n) (a : Filled n u) (b : Filled n v)
    (h : pack n u=pack n v) : u=v := by
  have eq := num_inj (inside a) (inside b) ((count two _).trans (count two _).symm) h
  simp only [digits,List.cons.injEq] at eq
  exact Prod.ext (funext fun i => extract _ _ _ eq.2 i (complete_labels _ i)) eq.1

-- 对任意算法给出的互异合法盘列表，长度都不超过显式位数允许的总数。
theorem no_more (two : 2≤n) {w : List (Normal n)} (d : Distinct w)
    (ok : ∀ x, x∈w → Filled n x) : w.length≤2^(inputBits n) := by
  let code := fun x : Normal n => pack n x
  have fresh : Distinct (w.map code) := by
    induction w with
    | nil => exact trivial
    | cons a w ih =>
      refine ⟨?_,ih d.2 (fun x hx => ok _ (by simp [hx]))⟩
      intro ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp ha
      have eq := injective two (ok x (by simp [hx])) (ok a (by simp)) e
      exact d.1 (eq ▸ hx)
  let all := (Belt.indices (2^(inputBits n))).map Fin.val
  have l := length_le fresh (r:=all) (by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    let v : Fin (2^(inputBits n)) := ⟨code x,bounded two (ok x hx)⟩
    exact List.mem_map.mpr ⟨v,all_indices v,rfl⟩)
  simpa only [all,List.length_map,Belt.index_size] using l

end Geo.Serial
#print axioms Geo.Serial.no_more

