-- SPDX-License-Identifier: MIT
import EditHoles

/-!
等距当且仅当不能延拓的原字互不相邻。加一个不受约束的可见位后，
等距当且仅当每个原字都可延拓。无需枚举盘面或额外判断解长。
-/
namespace Grid.Duo.Middle.Edition
open Physical PuzzleLogic SwitchCost
open Small (once)
variable {B : Type} {q : Nat} {G : Graph B}

def CenterRule (T : Chart G q once) (Z : Bits q → Prop) :=
  ∀ x A, T.shows (center 1 x) A → (G.ok A ↔ Z x)

theorem raw_bad (T : Chart G q once) (Z : Bits q → Prop) (cut : CenterRule T Z)
    (x : Bits q) : Missing T (center 1 x) ↔ ¬Z x := by
  constructor
  · intro bad ok
    obtain ⟨A,a⟩ := T.exists_at (center 1 x)
    exact bad A a ((cut x A a).mpr ok)
  exact fun bad A a low => bad ((cut x A a).mp low)

theorem edges (T : Chart G q once) (Z : Bits q → Prop) (cut : CenterRule T Z)
    (room : 3≤width q 1) :
    Straight G ↔ ¬∃ x y, distance x y=1 ∧ ¬Z x ∧ ¬Z y := by
  rw [criterion T room]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨u,v,p,l,r⟩
    have a := bad_center T l
    have c := bad_center T r
    have ne : u≠v := fun t => by rw [t,ham_refl] at p; omega
    exact ⟨_,_,read_edge once a c ne (Nat.le_of_eq p),
      (raw_bad T Z cut _).mp (a ▸ l),(raw_bad T Z cut _).mp (c ▸ r)⟩
  rintro ⟨x,y,e,l,r⟩
  exact ⟨center 1 x,center 1 y,by rw [separation,e],(raw_bad T Z cut x).mpr l,(raw_bad T Z cut y).mpr r⟩

def trim (w : Bits (q+1)) : Bits q := fun i => w (leftIdx 1 i)

theorem trim_cat (x : Bits q) (b : Bits 1) : trim (cat x b)=x :=
  funext (catL x b)

theorem universal (T : Chart G (q+1) once) (Z : Bits q → Prop)
    (cut : CenterRule T (fun w => Z (trim w))) (hq : 1≤q) :
    Straight G ↔ ∀ x, Z x := by
  have room : 3≤width (q+1) 1 := by simp only [width,Nat.mul_one]; omega
  rw [edges T _ cut room]
  constructor
  · intro ok x
    apply Classical.byContradiction
    intro no
    apply ok
    refine ⟨cat x (zeros 1),cat x (ones 1),?_,?_,?_⟩
    · rw [distance_cat,ham_refl,Grid.Duo.Middle.opposite]
    · rwa [trim_cat]
    rwa [trim_cat]
  exact fun yes ⟨x,_,_,bad,_⟩ => bad (yes (trim x))

#print axioms raw_bad
#print axioms edges
#print axioms universal

end Grid.Duo.Middle.Edition
