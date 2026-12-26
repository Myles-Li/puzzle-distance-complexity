-- SPDX-License-Identifier: MIT
-- 方片装配的平移、端口和整图定义。所有格子按横坐标、纵坐标排列。
import TileSpec
import RouteMap
import Solo
namespace Tiles
open TileCharge Coarse
open Upper.Forge

variable {b c p q : Cell} {u : Port}

@[simp] theorem flip_flip (u : Port) : u.flip.flip = u := by
  cases u; simp [Port.flip]

@[simp] theorem back (u : Port) (b : Cell) : u.flip.neighbor (u.neighbor b) = b := by
  rcases u with ⟨a,h,l⟩
  cases b
  cases a <;> cases h <;> simp [Port.flip,Port.neighbor] <;> omega

theorem port_at (u : Port) : Local u.foot ∧ ¬Indoor u.foot ∧ u.foot≠source ∧ u.foot≠elbow := by
  rcases u with ⟨a,h,l⟩
  have small := l.isLt
  cases a <;> cases h <;>
    simp only [Port.foot,Local,Indoor,source,elbow,Ne,Prod.mk.injEq,Bool.false_eq_true,↓reduceIte] <;>
    omega

theorem bridge_adj (b : Cell) (u : Port) :
    Adj (origin b u.foot) (origin (u.neighbor b) u.flip.foot) := by
  rcases u with ⟨a,h,l⟩
  cases a <;> cases h <;> simp [Adj,origin,Port.foot,Port.neighbor,Port.flip] <;> omega

theorem indoor_local (h : Indoor p) : Local p := by unfold Local; unfold Indoor at h; omega

theorem origin_inj (hp : Local p) (hq : Local q) (e : origin b p=origin c q) :
    b=c ∧ p=q := by
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [origin] at x y
  unfold Local at hp hq
  exact ⟨Prod.ext (by omega) (by omega),Prod.ext (by omega) (by omega)⟩

theorem origin_cancel (e : origin b p=origin b q) : p=q := by
  simp only [origin,Prod.mk.injEq] at e
  exact Prod.ext (by omega) (by omega)

theorem origin_adj (b : Cell) (h : Adj p q) : Adj (origin b p) (origin b q) := by
  simp only [origin,Adj]; unfold Adj at h; omega

@[simp] theorem zero_move (p : Cell) : origin source p = p := by simp [source,origin]

theorem zero_inv (h : Local p) (hq : Local q) (e : origin b p=q) : b=source ∧ p=q :=
  origin_inj h hq (e.trans (zero_move q).symm)

theorem source_local : Local source := by unfold Local source; decide
theorem elbow_local : Local elbow := by unfold Local elbow; decide

theorem translated_pin {t : Fork} {j : Nat} :
    ({t with pos:=origin b t.pos} : Fork).pin (origin b q) j ↔ t.pin q j := by
  cases q
  simp only [Fork.pin,westOf,eastOf,northOf,southOf,origin,Prod.mk.injEq]
  omega

theorem local_pin {t : Fork} {j : Nat}
    (h : ({t with pos:=origin b t.pos} : Fork).pin q j) :
    ∃ p, q=origin b p ∧ t.pin p j := by
  let p : Cell := (q.1-65*b.1,q.2-65*b.2)
  have eq : q=origin b p := by apply Prod.ext <;> simp [origin,p] <;> omega
  rw [eq] at h
  exact ⟨p,eq,translated_pin.mp h⟩

namespace Map

def fork (a : Map) (v : Nat) : Fork :=
  { a.hub v with pos := origin (a.box v) (a.hub v).pos }

-- Arm b i p y 表示片 b 的局部端点 p 有一条 i 号线通向全局刻度 y。
def Arm (a : Map) (b : Cell) (i : Nat) (p y : Cell) :=
  (∃ q, a.Touch b i p q ∧ y=origin b q) ∨
  ∃ u : Port, a.lead b u=some i ∧ p=u.foot ∧ y=origin (u.neighbor b) u.flip.foot

def Plain (a : Map) (x y : Cell) (j : Nat) :=
  ∃ b i p, a.Arm b i p y ∧ x=origin b p ∧ a.label b i=j

def drawing (a : Map) (P : Nat) : Drawing :=
  { wire := fun x y j => a.Plain x y j ∨ x=source ∧ y=elbow ∧ j=P
    real := a.real
    fork := a.fork }

theorem Touch.symm {a : Map} {b : Cell} {i : Nat} (h : a.Touch b i p q) : a.Touch b i q p :=
  Or.symm h

theorem plain_at {a : Map} {P j : Nat} (h : a.Plain p q j) :
    (a.drawing P).At p q j := .inl (.inl h)

theorem translated {a : Map} {i j P : Nat} (h : a.Touch b i p q) (e : a.label b i=j) :
    (a.drawing P).At (origin b p) (origin b q) j :=
  plain_at ⟨b,i,p,Or.inl ⟨q,h,rfl⟩,rfl,e⟩

theorem bridged {a : Map} {i j P : Nat} (h : a.lead b u=some i) (e : a.label b i=j) :
    (a.drawing P).At (origin b u.foot) (origin (u.neighbor b) u.flip.foot) j :=
  plain_at ⟨b,i,u.foot,Or.inr ⟨u,h,rfl,rfl⟩,rfl,e⟩

theorem bent (a : Map) (P : Nat) : (a.drawing P).At source elbow P :=
  .inl (.inr ⟨rfl,rfl,rfl⟩)

end Map
end Tiles


