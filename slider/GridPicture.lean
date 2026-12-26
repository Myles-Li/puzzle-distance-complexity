-- SPDX-License-Identifier: MIT
import GridSignal

/-!
由粗格单位边和实格裁切公式推出普通交口的完整下界证书。
远端含接缝的管段不会穿进交口，角落的两条侧管与对角阶梯单独排除。
-/
namespace Grid
open TileCharge Physical Coarse Upper
variable {a : Drawing} {d : RootPlan} {b : Scale}
variable {p q x y : Cell} {i : Bool} {j k v : Nat}

def table (b : Scale) (t : Fork) : Ports :=
  ⟨(b.row t.pos.1+2,b.row t.pos.2+2),t.w,t.e,t.n,t.s,0,0,0,0⟩

theorem front_pin {t : Fork} (h : t.pin (ahead i t.pos) j) :
    j = if i then t.s else t.e := by
  cases i <;> simp [Fork.pin,ahead,eastOf,westOf,northOf,southOf] at h ⊢ <;> omega

theorem back_pin {t : Fork} (eq : t.pos = ahead i p) (h : t.pin p j) :
    j = if i then t.n else t.w := by
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases i <;> simp [ahead,eastOf,westOf,northOf,southOf] at x y ⊢ <;> omega

theorem Lane.front (h : Lane a d b i p x) (pr : Print a d b)
    (wire : a.At p (ahead i p) j) (real : a.real v) (pos : (a.fork v).pos = p) :
    (table b (a.fork v)).located d.D j x := by
  subst p
  have which := front_pin (pr.drawing.pin v real _ _ wire)
  have valid := trim_yes d (show JunctionAt a (a.fork v).pos from ⟨v,real,rfl⟩)
  have dis := pr.drawing.ids _ real
  simp only [Fork.ids,Junction.distinct,List.mem_cons,not_or] at dis
  unfold Lane at h
  rw [valid] at h
  cases i <;> simp [along,across] at h which <;> rw [which] <;>
    simp [table,Ports.located,Ports.ids,localize,Junction.east,Junction.west,Junction.north,
      Junction.south] <;> omega

theorem Lane.back (h : Lane a d b i p x) (pr : Print a d b)
    (wire : a.At p (ahead i p) j) (real : a.real v) (pos : (a.fork v).pos = ahead i p) :
    (table b (a.fork v)).located d.D j x := by
  have w := at_flip wire
  rw [← pos] at w
  have which := back_pin pos (pr.drawing.pin v real _ _ w)
  have valid := trim_yes d (show JunctionAt a (ahead i p) from ⟨v,real,pos⟩)
  have dis := pr.drawing.ids _ real
  simp only [Fork.ids,Junction.distinct,List.mem_cons,not_or] at dis
  unfold Lane at h
  rw [valid] at h
  cases i <;> simp [along,across] at h which <;> rw [which] <;>
    simp [table,Ports.located,Ports.ids,localize,Junction.east,Junction.west,Junction.north,
      Junction.south,pos,ahead,eastOf,southOf,Scale.row_next] <;> omega

theorem Splice.away (h : Splice b i p x) (near : b.Close q x (4*b.R)) : False := by
  have t := b.thick
  rcases h.fits.pin (near.mono (by omega)) with eq | eq <;> subst q <;> cases i <;>
    simp [Splice,Scale.Close,Scale.row_next,ahead,eastOf,southOf,along,across] at h near <;> omega

theorem CapCell.small (cap : CapCell d i x) (pr : Print a d b) : b.Close source x (4*b.R) := by
  have upper := pr.tip_bound i
  have lower := d.tip_lo i
  have loc := cap.hull
  have := b.thick
  cases i <;> simp [Scale.Close,Scale.row_zero,source,along,across] at loc ⊢ <;> omega

theorem Print.at_port (pr : Print a d b) (real : a.real v)
    (near : b.Close (a.fork v).pos x (4*b.R)) (tx : d.tube x = some j) :
    (table b (a.fork v)).located d.D j x := by
  obtain ⟨p,q,wire,ink⟩ := pr.ink _ _ tx
  have t := b.thick
  have ends := (ink.fits pr).pin (near.mono (by omega))
  have off := pr.drawing.off v real
  cases ink with
  | line lane =>
    rcases ends with front | back
    · exact lane.front pr wire real front
    exact lane.back pr wire real back
  | joint h => exact False.elim (h.away near)
  | head cap => exact False.elim (off.1 (near.unique ((cap.small pr).mono (by omega))))
  | trunk => exact False.elim (ends.elim off.1 off.2)

theorem remote_is {x : Cell} (h : d.remote x = some j) :
    d.corner x = false ∧ d.tube x = some j := by
  unfold RootPlan.remote at h
  cases z : d.corner x <;> simp [z] at h ⊢
  exact h

def Print.picture (pr : Print a d b) : Picture d.remote d.g d.D (d.allowance+1) where
  ports v := table b (a.fork v)
  near v x := a.real v ∧ b.Close (a.fork v).pos x (4*b.R)
  real := a.real
  unique := by
    rintro u v x ⟨ru,nu⟩ ⟨rv,nv⟩
    have := b.thick
    exact pr.drawing.unique u v ru rv (nu.unique (nv.mono (by omega)))
  close := by
    intro x y j k hx hy diff le
    obtain ⟨fx,tx⟩ := remote_is hx
    obtain ⟨_,ty⟩ := remote_is hy
    rcases pr.close tx ty diff le with ⟨cx,_⟩ | ⟨_,_,v,real,nx,ny⟩
    · rw [fx] at cx
      contradiction
    exact ⟨v,real,⟨real,nx⟩,⟨real,ny⟩⟩
  no_repeat := pr.drawing.ids
  count := pr.drawing.count
  distinct := pr.drawing.distinct
  list := pr.drawing.list
  identify := pr.drawing.identify
  fee := fun v rv => (pr.drawing.free v rv).symm
  spot := fun _ real _ _ hit t => pr.at_port real hit.2 (remote_is t).2

#print axioms Print.at_port
#print axioms Print.picture

end Grid
