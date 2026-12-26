-- SPDX-License-Identifier: MIT
-- 桥的两端伸入交换框。dir=true 表示上游起点，dir=false 表示下游终点。
import RibbonWire
import RibbonCoreValid
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace RibbonLayout.Bridge
open TileCharge Path
variable {m i c j h : Nat} {cs : List Nat} {k l : Fin 4} {s t : Port} {p : Cell} {a b : Bool}

def stubArc (k : Fin 4) (b dir : Bool) :=
  if b then Core.Arc.stem k dir else Core.Arc.exit (!dir) k
def stub (cs : List Nat) (k : Fin 4) (h : Nat) (b dir : Bool) :=
  Core.route (center h (col cs h)) (stubArc k b dir)
def fullStart (cs : List Nat) (k : Fin 4) : Port → Cell
  | .frame j => topPort j k
  | .box h b => Core.first (center h (col cs h)) (stubArc k b true)
def fullFinish (cs : List Nat) (k : Fin 4) : Port → Cell
  | .frame j => bottomPort cs.length j k
  | .box h b => Core.first (center h (col cs h)) (stubArc k b false)

def front (cs : List Nat) (k : Fin 4) : Port → Path
  | .frame j => wire cs k (.frame j)
  | .box h b => (stub cs k h b true).join (wire cs k (.box h b))
def full (cs : List Nat) (k : Fin 4) (s : Port) : Path :=
  match target cs s with
  | .frame _ => front cs k s
  | .box h b => (front cs k s).join (stub cs k h b false).rev

def Sleeve (cs : List Nat) (k : Fin 4) (s : Port) (dir : Bool) (p : Cell) :=
  ∃ h b, s=.box h b ∧ (stub cs k h b dir).Has p
def rim (cs : List Nat) (k : Fin 4) (s : Port) (dir : Bool) :=
  if dir then source cs k s else sink cs k s

theorem stub_nice (cs : List Nat) (k : Fin 4) (h : Nat) (b d : Bool) :
    Core.Nice (Core.first (center h (col cs h)) (stubArc k b d))
      (Core.last (center h (col cs h)) (stubArc k b d)) (stub cs k h b d) :=
  Core.nice _ _

variable {d d' : Bool} {h' : Nat}
theorem stub_end (cs : List Nat) (k : Fin 4) (h : Nat) (b d : Bool) :
    Core.last (center h (col cs h)) (stubArc k b d)=rim cs k (.box h b) d := by
  cases b <;> cases d <;>
    simp [Core.last,stubArc,Core.xPort,Core.yPort,Core.shift,rim,source,sink,
      targetAt,sourceAt,north,south,west,eastPort] <;> omega

theorem stub_not_internal (k : Fin 4) (b d : Bool) : ¬Core.Internal (stubArc k b d) := by
  cases b <;> exact id

theorem port_border (cs : List Nat) (k : Fin 4) (h : Nat) (b d : Bool) :
    ¬Core.inside (center h (col cs h)) (rim cs k (.box h b) d) := by
  rw [← stub_end]
  cases b <;> cases d <;>
    simp [Core.inside,Core.last,stubArc,Core.xPort,Core.yPort,Core.shift] <;> omega

theorem core_unique (a : core h (col cs h) p) (b : core h' (col cs h') p) : h=h' := by
  simp only [core,center,layerY,H] at a b
  omega

theorem wire_outside (g : Schedule m cs) (hs : s.Valid m cs.length)
    (hp : (wire cs k s).Has p) (hh : h<cs.length) :
    ¬Core.inside (center h (col cs h)) p := by
  intro inside
  have box : core h (col cs h) p := by
    simp only [core,Core.inside] at inside ⊢
    omega
  rcases wire_core g hs hp hh box with ⟨b,rfl,eq⟩|⟨b,e,eq⟩
  · subst p; exact port_border cs k h b true inside
  rw [e] at eq
  subst p; exact port_border cs k h b false inside

theorem sleeve_wire (g : Schedule m cs) (hs : s.Valid m cs.length) (ht : t.Valid m cs.length)
    (a : Sleeve cs k s d p) (b : (wire cs l t).Has p) : p=rim cs k s d := by
  obtain ⟨h,e,rfl,z⟩ := a
  exact (Core.border z (wire_outside g ht b hs)).2.trans (stub_end _ _ _ _ _)

theorem sleeve_disjoint (z : Sleeve cs k s d p) (w : Sleeve cs l t d' p) :
    s=t ∧ k=l ∧ d=d' := by
  obtain ⟨h,a,rfl,u⟩ := z
  obtain ⟨r,b,rfl,v⟩ := w
  have x : core h (col cs h) p := Core.bounds u
  have y : core r (col cs r) p := Core.bounds v
  obtain rfl := core_unique x y
  have f := (stub_nice _ _ _ _ _).covers _ u
  have q := (stub_nice _ _ _ _ _).covers _ v
  suffices k=l ∧ a=b ∧ d=d' from ⟨congrArg _ this.2.1,this.1,this.2.2⟩
  cases a <;> cases b <;> cases d <;> cases d' <;>
    simp [Core.region,Core.between,Core.first,Core.last,Core.point,Core.yPort,Core.xPort,
      Core.shift,Core.stripe,Core.rim,stubArc,offset] at f q ⊢
  all_goals try omega
  all_goals exact Fin.ext (by omega)

theorem stub_join_start (g : Schedule m cs) (hh : h<cs.length) (b : Bool) (k : Fin 4) :
    (stub cs k h b true).finish=(wire cs k (.box h b)).start := by
  rw [(stub_nice _ _ _ _ _).finish,stub_end,wire_start (s:=.box h b) g hh]; rfl

end RibbonLayout.Bridge
#print axioms RibbonLayout.Bridge.sleeve_disjoint
#print axioms RibbonLayout.Bridge.wire_outside
