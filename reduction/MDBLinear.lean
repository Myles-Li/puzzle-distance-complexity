-- SPDX-License-Identifier: MIT
import MDBMatch
import MDBPlay
import MDBProbe
/-!
通用双射的线性解码和计数验证。遍历一次方向串，按出现过的标记边
填满模式数组。解码器在网络表示给定后不重新编译布局。
-/
namespace MDBudget.Match
open MDJoin MDGrid MDCalls MDFlow.Bip
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 2000
variable {A T C : Type} [DecidableEq T] [DecidableEq C] {N : MDFlow.Net T C}
    {P : A → Prop} {f : A → T → Bool} {g : (T → Bool) → A}
    {xs : A → List (MDFlow.Port T C)} {a : A} {ds : List Arrow.Dir}

def scan (N : MDFlow.Net T C) (ds : List Arrow.Dir) :=
  Probe.decode (side N) N.taps.seq.length ds

theorem scan_ok (N : MDFlow.Net T C) (ds : List Arrow.Dir) :
    (scan N ds).time=2*ds.length+N.taps.seq.length+2 ∧
    (scan N ds).val.size=N.taps.seq.length :=
  ⟨(Probe.decode_ok _ _ _).1,(Probe.decode_ok _ _ _).2.1⟩

def modes (N : MDFlow.Net T C) (ds : List Arrow.Dir) (t : T) :=
  (scan N ds).val.getD (tapIndex N t) false

theorem by_signal (g : (T → Bool) → A) (h : strict N ds) :
    g (modes N ds)=read N g ds :=
  congrArg g (Probe.all_exact N ds h.1 (h.2.trans (score N)))

theorem verify_ok (N : MDFlow.Net T C) (ds : List Arrow.Dir) :
    let r := Raster.testM (side N) (Output.entries (side N) (start N)) ds
    (r.val=true ↔ strict N ds) ∧ r.time≤7*(side N*side N)+5*ds.length+9 :=
  Raster.testM_ok (solid N) ds

namespace Law
variable (r : Law N P f g xs)

theorem exact_modes (h : P a) :
    modes N (write N f xs a)=f a :=
  Probe.recovered N (r.forward a h).1

theorem inverse_fast (h : strict N ds) :
    P (g (modes N ds)) ∧ write N f xs (g (modes N ds))=ds := by
  rw [by_signal g h]; exact r.back h

theorem bit_count {k : Nat} (c : Card P k) :
    Card (fun v => (Raster.guess (side N) (Output.entries (side N) (start N)) v).val=true) k := by
  have w := Raster.counted (solid N)
  rw [r.census c] at w
  exact w

theorem unique (h : P a) :
    (∀ ds,shortest N ds → ds=write N f xs a) ↔ (∀ b,P b → b=a) := by
  constructor
  · exact fun x b t => r.injective t h (x _ (r.known t))
  intro m ds q
  have e := (prices N (r.minimum h)).mp q
  obtain ⟨b,t,w,_⟩ := r.surjective e
  rw [m b t] at w
  exact w.symm

theorem another_fast (h : P a) (q : shortest N ds) :
    P (g (modes N ds)) ∧ (ds ≠ write N f xs a ↔ g (modes N ds)≠a) := by
  obtain ⟨t,e⟩ := r.inverse_fast ((prices N (r.minimum h)).mp q)
  refine ⟨t,fun k z => k (e.symm.trans (congrArg (write N f xs) z)),?_⟩
  exact fun k z => k (r.injective t h (e.trans z))

#print axioms exact_modes
#print axioms bit_count
#print axioms another_fast
end Law
end MDBudget.Match
