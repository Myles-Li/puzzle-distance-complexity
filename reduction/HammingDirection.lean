-- SPDX-License-Identifier: MIT
import HammingMotion

/-! 方向位参与公式，根本身不加费用。
    从所有最短解反读最优方向位，给定任意最近赋值又能实现它。 -/
namespace PuzzleLogic
open SwitchCost
open Physical (Pos Board Walk RootPlan BothEnds emb sideStep)
variable {s a n : Nat} {w : List (Pos n)} {i j : Bool}

/-- 标准右下角空格。false 对应横向，true 对应纵向，坐标旋回左上后检查。 -/
def Starts (w : List (Pos n)) (i : Bool) :=
  ∃ q tail, emb q=sideStep i ∧ w.map turn=q::tail

def OnlySide (β : Pos n) (w : List (Pos n)) (i : Bool) :=
  BothEnds (turn β) (w.map turn) i ∧ sideStep (!i) ∉ (turn β::w.map turn).map emb

def Via (β : Pos n) (A : Board n) (i : Bool) :=
  ∃ w, Optimal (ordinary β) A w ∧ Starts w i

def Must (β : Pos n) (A : Board n) (i : Bool) :=
  Reach (ordinary β) A ∧ ∀ w, Optimal (ordinary β) A w → Starts w i

theorem Starts.unique (p : Starts w i) (q : Starts w j) : i=j := by
  obtain ⟨u,_,hu,wu⟩ := p
  obtain ⟨v,_,hv,wv⟩ := q
  have eq := (List.cons.inj (wu.symm.trans wv)).1
  subst v
  have step := hu.symm.trans hv
  cases i <;> cases j <;> first | rfl | contradiction

theorem OnlySide.starts {β : Pos n} (h : OnlySide β w i) : Starts w i := by
  obtain ⟨q,head,_,e,a,_⟩ := h.1
  exact ⟨q,head,e,a⟩

theorem starts_iff : Starts w i ↔ ∃ q tail, emb (turn q)=sideStep i ∧ w=q::tail := by
  cases w with
  | nil => simp [Starts]
  | cons p qs =>
    simp [Starts]
    constructor <;> rintro ⟨q,e,rfl⟩ <;> exact ⟨_,e,rfl⟩

def Directed (f : Form (Raw s a)) (q : Bits s) (iy : Bool × Bits a) :=
  f.eval (rawInput iy.1 q iy.2)=true

def control (f : Form (Raw s a)) := Chip.compile none f

instance eqControl (f : Form (Raw s a)) : DecidableEq (control f).G :=
  (control f).eqGate

theorem control_size (f : Form (Raw s a)) :
    (control f).gates.seq.length≤4*f.size ∧
    (control f).schedule.depth≤(control f).gates.seq.length :=
  Chip.compile_cost _ _

def directChange (f : Form (Raw s a)) :
    Change (Directed f) (AIGModel (control f).schedule (rawPin a)) where
  expand q iy := rawInput iy.1 q iy.2
  project _ x := (x none,rawProof x)
  good q iy h := ⟨by rw [control,Chip.compile_eval]; exact h,fun _ => rfl⟩
  sound q x h := by
    have eq : rawQuery x=q := funext h.2
    have e := h.1
    rw [control,Chip.compile_eval] at e
    change f.eval (rawInput (x none) q (rawProof x))=true
    rwa [←eq,raw_restores]

structure Steering (f : Form (Raw s a)) where
  T : Type
  [deq : DecidableEq T]
  wire : ArcNet.Network T
  φ : AIG.Vertex (Raw s a) (control f).G → T
  program : AIG.Program (control f).net (rawEnum s a) (control f).gates wire φ
  side : Nat
  blank : Pos side
  input : Bits s → Board side
  root : Bits s → RootPlan
  base : Nat
  sheets : Sheets (control f).schedule program none (rawPin a) blank input root base
  paint : Paint root

namespace Steering
attribute [local instance] Steering.deq
variable {f : Form (Raw s a)} (d : Steering f)

def panel : Panel s :=
  ⟨d.side,turn d.blank,turn_corner d.blank (d.sheets.fixed (zeros s)).home,
    d.base,fun z => transform (d.input z),
    (d.paint.gates d.sheets.fixed d.sheets.cover).rotate⟩

theorem embed : Embed (physical d.panel.blank) (Directed f) d.base d.panel.board :=
  (d.sheets.embed.change (directChange f)).rotate

theorem ordinaryEmbed (h : Feasible (Directed f)) :
    Embed d.panel.rule (Directed f) d.base d.panel.board :=
  d.embed.ordinary h

theorem displacement (z : Bits s) (p : Pos d.side) :
    TileCharge.MD (emb (d.panel.board z p)) (emb p) ≤ 2 :=
  rotated_distance (d.sheets.fixed z) (d.sheets.cover z) _

theorem create (z q : Bits s) (iy : Bool × Bits a) (ok : Directed f q iy) :
    ∃ w, d.panel.rule.valid (d.panel.board z) w ∧
      w.length=d.base+2*distance z q ∧ Starts w iy.1 := by
  obtain ⟨w,good,len,v,h,t,dir,first,_⟩ :=
    d.sheets.constructEnds z q _ ((directChange f).good q iy ok)
  refine ⟨w.map turn,⟨turn d.blank,turn_solve good⟩,by simpa using len,v,h,dir,?_⟩
  rw [List.map_map,show turn ∘ (@turn d.side)=id by funext x; exact turn_twice x,List.map_id,first]

/-- 任意最短解的首尾都由同一个最优赋值决定，而且不访问另一个角邻格。 -/
theorem decode (h : Feasible (Directed f)) (z : Bits s) (w : List (Pos d.side))
    (opt : Optimal d.panel.rule (d.panel.board z) w) :
    ∃ q iy, Directed f q iy ∧ w.length=d.base+2*distance z q ∧
      OnlySide d.panel.blank w iy.1 ∧
      ∀ p jb, Directed f p jb → distance z q≤distance z p := by
  have e := d.ordinaryEmbed h
  have cap : w.length≤d.base+2*s := opt.2.threshold.mp (e.cap h z)
  have solve := (move_iff (closedHole (d.embed.reach h z)) w).mp opt.1
  have walk := turn_restore (β:=d.blank) (A:=d.input z) solve
  obtain ⟨q,x,ok,low,tight⟩ := d.sheets.extractEnds z _ walk (by simpa using cap)
  rw [List.length_map] at low tight
  have model := (directChange f).sound q x ok
  have small (p : Bits s) (jb : Bool × Bits a) (y : Directed f p jb) :
      w.length≤d.base+2*distance z p := by
    obtain ⟨u,v,c⟩ := e.make z p jb y
    exact Nat.le_trans (opt.2.2 _ v) (Nat.le_of_eq c)
  have eq := Nat.le_antisymm (small _ _ model) low
  refine ⟨_,_,model,eq,?_,fun p j y => by have := small p j y; omega⟩
  change OnlySide (turn d.blank) w (x none)
  rw [OnlySide,turn_twice]
  exact tight eq.symm

theorem via_iff (h : Feasible (Directed f)) (z : Bits s) (i : Bool) :
    Via d.panel.blank (d.panel.board z) i ↔
      ∃ q y, Directed f q (i,y) ∧
        ∀ p jb, Directed f p jb → distance z q≤distance z p := by
  constructor
  · rintro ⟨w,opt,first⟩
    obtain ⟨q,⟨j,y⟩,v,_,only,lo⟩ := d.decode h z w opt
    have eq : j=i := only.starts.unique first
    exact ⟨q,y,eq ▸ v,lo⟩
  rintro ⟨q,y,ok,lo⟩
  obtain ⟨w,v,len,first⟩ := d.create z q _ ok
  have cost := ((d.ordinaryEmbed h).exact h z (distance z q)).mpr ⟨⟨q,_,ok,rfl⟩,lo⟩
  exact ⟨w,(cost.optimal v).mpr len,first⟩

theorem via_zero (z : Bits s) (here : ∃ iy, Directed f z iy) (i : Bool) :
    Via d.panel.blank (d.panel.board z) i ↔ ∃ y, Directed f z (i,y) := by
  obtain ⟨t,u⟩ := here
  rw [d.via_iff ⟨z,t,u⟩]
  constructor
  · rintro ⟨q,y,v,lo⟩
    have e := lo _ _ u
    rw [ham_refl] at e
    rw [ham_zero.mp (Nat.eq_zero_of_le_zero e)]
    exact ⟨y,v⟩
  rintro ⟨y,v⟩
  exact ⟨z,y,v,by rw [ham_refl]; exact fun _ _ _ => Nat.zero_le _⟩

end Steering

#print axioms Steering.create
#print axioms Steering.decode
#print axioms Steering.via_iff
#print axioms Steering.via_zero
end PuzzleLogic
