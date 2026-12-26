-- SPDX-License-Identifier: MIT
import GridTriple

/-!
每个维数只用一份公式、一组几何、一个公共底价。前 3m 位可变，
后 m+1 位固定为隐藏串和一个零位。重复码多付一位即可无视隐藏串。
-/
namespace Grid.Valley
open PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m : Nat}

abbrev width (m : Nat) := TripleSize m + (m+1)
abbrev Logic (m : Nat) := Statement (width m) (Fin 0)

def suffix (t : Bits m) (b : Bool) := cat t (bit b)
def full (w : Bits (TripleSize m)) (t : Bits m) (b : Bool) := cat w (suffix t b)
def key (t : Bits m) (w : Bits (TripleSize m)) := full w t false

def clause (i : Fin m) : Logic m :=
  let a := atom (.inl (leftIdx (m+1) (firstPos i)))
  let b := atom (.inl (leftIdx (m+1) (secondPos i)))
  let c := atom (.inl (leftIdx (m+1) (thirdPos i)))
  let t := atom (.inl (rightIdx (TripleSize m) (leftIdx 1 i)))
  let v := atom (.inl (rightIdx (TripleSize m) (rightIdx m (0 : Fin 1))))
  yes (yes (equal a b) (equal a c)) (either v (equal a t))

def script (m : Nat) := each (@clause m)

theorem size (m : Nat) : (script m).size ≤ m*14+1 :=
  each_size (k:=13) (@clause m) (fun _ => Nat.le_refl _)

theorem full_spec (x y z t : Bits m) (b : Bool) (u : Bits 0) :
    Holds (script m) (full (triple x y z) t b) u ↔ x=y ∧ x=z ∧ (b=true ∨ x=t) := by
  simp only [Holds,script,each_eval,clause,eval_yes,eval_equal,eval_either,eval_atom,
    leftVal,full,triple,suffix,firstPos,secondPos,thirdPos,catL,catR,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bit]
  constructor
  · intro h
    refine ⟨funext (fun i => (h i).1.1),funext (fun i => (h i).1.2),?_⟩
    by_cases e : b=true
    · exact .inl e
    exact .inr (funext (fun i => (h i).2.resolve_left e))
  rintro ⟨rfl,rfl,h⟩ i
  exact ⟨⟨rfl,rfl⟩,h.imp_right (fun e => congrFun e i)⟩

theorem supported (x t : Bits m) (b : Bool) (u : Bits 0) :
    Holds (script m) (full (copies x) t b) u ↔ (b=true ∨ x=t) := by
  simp only [copies,full_spec,true_and]

theorem decompose (w : Bits (width m)) :
    ∃ x y z t : Bits m, ∃ b, w = full (triple x y z) t b := by
  let p := headPart (TripleSize m) (m+1) w
  let s := tailPart (TripleSize m) (m+1) w
  let t := headPart m 1 s
  let b := tailPart m 1 s
  have e : bit (b 0) = b := by
    funext i
    have h : i=0 := Fin.ext (by omega)
    rw [h]; rfl
  refine ⟨fstBlk m p,sndBlk m p,thdBlk m p,t,b 0,?_⟩
  rw [tripleForm,full,suffix,e]
  dsimp only [t,b,p,s]
  rw [cat_both,cat_both]

theorem supported_only {w : Bits (width m)} {u : Bits 0}
    (h : Holds (script m) w u) :
    ∃ x t : Bits m, ∃ b, w = full (copies x) t b ∧ (b=true ∨ x=t) := by
  obtain ⟨x,y,z,t,b,rfl⟩ := decompose w
  obtain ⟨rfl,rfl,ok⟩ := (full_spec _ _ _ _ _ _).mp h
  exact ⟨x,t,b,rfl,ok⟩

#print axioms size
#print axioms full_spec
#print axioms supported_only

def penalty (t x : Bits m) := if distance x t = 0 then 0 else 1

def value (t : Bits m) (w : Bits (TripleSize m)) := noise w + penalty t (decode w)

theorem free (t : Bits m) : penalty t t = 0 := by simp [penalty,ham_refl]

theorem paid {x t : Bits m} (ne : x ≠ t) : penalty t x = 1 := by simp [penalty,ham_zero,ne]

theorem charge (w : Bits (TripleSize m)) (t : Bits m) :
    Nearest (Holds (script m)) (key t w) (value t w) := by
  constructor
  · by_cases eq : decode w = t
    · refine ⟨full (copies (decode w)) t false,zeros 0,(supported _ _ _ _).mpr (.inr eq),?_⟩
      rw [key,full,full,distance_cat,ham_refl,value,eq,free]
      simp [noise,eq]
    refine ⟨full (copies (decode w)) t true,zeros 0,(supported _ _ _ _).mpr (.inl rfl),?_⟩
    rw [key,full,full,distance_cat,suffix,suffix,distance_cat,ham_refl,value,paid eq]
    rfl
  intro u z h
  obtain ⟨x,r,b,rfl,ok⟩ := supported_only h
  rw [key,full,full,distance_cat,suffix,suffix,distance_cat,value]
  have lower := nearest w x
  by_cases e : decode w = t
  · rw [e,free]; omega
  rw [paid e]
  by_cases ex : decode w = x
  · rcases ok with rfl|rfl
    · rw [show distance (bit false) (bit true) = 1 from rfl]
      omega
    have diff : distance t x ≠ 0 := fun h => e (ex.trans (ham_zero.mp h).symm)
    omega
  have diff : distance (decode w) x ≠ 0 := fun h => ex (ham_zero.mp h)
  omega

theorem unique (t : Bits m) (w : Bits (TripleSize m)) :
    value t w = 0 ↔ w = copies t := by
  constructor
  · intro h
    have d : decode w=t := by
      apply Classical.byContradiction
      intro ne
      rw [value,paid ne] at h
      omega
    rw [value,noise,d,free,Nat.add_zero] at h
    exact ham_zero.mp h
  rintro rfl
  rw [value,noise_copies,decode_copies,free]

theorem valley {x t : Bits m} (ne : x ≠ t) :
    value t (copies x) = 1 ∧ ∀ w, distance (copies x) w = 1 → value t w = 2 := by
  constructor
  · rw [value,noise_copies,decode_copies,paid ne]
  intro w step
  obtain ⟨d,n⟩ := one_error step
  rw [value,d,n,paid ne]

#print axioms charge
#print axioms unique
#print axioms valley

end Grid.Valley
