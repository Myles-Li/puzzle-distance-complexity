/-
SPDX-License-Identifier: MIT
逐牌作用和真实行走接口。每个输入格有一个输出位置和所载数字块的移动次数。
费用在所有标签上的总和必须精确等于实际空格交换次数。
-/
import RelativeRotate
open ClearRows Parking OptimalSearch
namespace Geo
abbrev XY := Int × Int

structure Token where
  pos : XY
  cost : Nat
  deriving DecidableEq

abbrev Flow := XY → Token
def unit : Flow := fun z => ⟨z,0⟩
def compose (f g : Flow) : Flow :=
  fun z => ⟨(g (f z).pos).pos,(f z).cost+(g (f z).pos).cost⟩
def md (x y : XY) := (x.1-y.1).natAbs+(x.2-y.2).natAbs

def Sound (n : Nat) (a b : XY) (f : Flow) : Prop :=
  ∀ {T : Type} (l : List T), Distinct l → (∀ i, i∈l) → ∀ x : Box T,
    Belt.Solid n x → x.2=a →
    ∃ y, Belt.Solid n y ∧ y.2=b ∧ (∀ i, y.1 i=(f (x.1 i)).pos) ∧
      Walk (RealEdge n) x (total (l.map (fun i => (f (x.1 i)).cost))) y

variable {n : Nat} {a b c : XY} {f g : Flow}

theorem sound_unit (n : Nat) (a : XY) : Sound n a a unit := by
  intro T l _ _ x ok blank
  refine ⟨x,ok,blank,fun _ => rfl,?_⟩
  simp only [unit,total_zero]
  exact .root

theorem Sound.join (left : Sound n a b f) (right : Sound n b c g) :
    Sound n a c (compose f g) := by
  intro T l clean all x ok blank
  obtain ⟨y,oy,by0,mapY,pa⟩ := left l clean all x ok blank
  obtain ⟨z,oz,bz,mapZ,pb⟩ := right l clean all y oy by0
  refine ⟨z,oz,bz,?_,?_⟩
  · intro i
    rw [mapZ,mapY]
    rfl
  · have eq : (fun i => (compose f g (x.1 i)).cost) =
        fun i => (f (x.1 i)).cost+(g (y.1 i)).cost := by
      funext i
      rw [mapY]
      rfl
    rw [eq,total_add]
    exact pa.join pb

theorem compose_assoc (f g h : Flow) : compose (compose f g) h=compose f (compose g h) := by
  funext z
  simp only [compose,Nat.add_assoc]

theorem compose_unit (f : Flow) : compose f unit=f := by
  funext z
  simp [compose,unit]

theorem unit_compose (f : Flow) : compose unit f=f := by
  funext z
  simp [compose,unit]

end Geo
