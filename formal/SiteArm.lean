-- SPDX-License-Identifier: MIT
import SiteBus
/-!
每个可选臂使用两条线。以端点朝向弧内观察，b=false 表示顺时针第 1 口，
b=true 表示第 2 口。第一个内点包含弧交口，两条臂所属的管号可不同。
-/
namespace Tiles.Job
open Coarse TileCharge Blocks DirectedTRVB Cubic RibbonLayout Mosaic
open Face (side rev)
variable {W : Type} [DecidableEq W] (j : Job W)

theorem two_enter (f : Face) (i k : Nat) (b : Bool) :
    (f.socket (middle b),if b then k else i)∈two f i k := by
  cases b
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.head _)

theorem two_return (f : Face) (i k : Nat) (b : Bool) :
    (f.socket (rev (middle b)),if b then i else k)∈two f i k := by
  cases b
  · exact List.Mem.tail _ (List.Mem.head _)
  · exact List.Mem.head _

theorem node_pass (v : V W) (s i b : Bool) :
    j.picture.pass (j.a.loc (v,s)) ((j.arm v s i).socket (middle b)) (j.channel v s i b) := by
  unfold pass
  rw [j.atNode]
  cases v with
  | none =>
    cases s
    · cases i
      · exact (Chart.inAppend _ _ _).mpr (.inl (by cases b <;> exact two_enter _ 0 1 _))
      · exact (Chart.inAppend _ _ _).mpr (.inr (by cases b <;> exact two_enter _ 1 0 _))
    · cases i
      · rw [j.rootSides.2.1]
        exact (Chart.inAppend _ _ _).mpr (.inl ((Chart.inAppend _ _ _).mpr
          (.inr (two_enter _ 0 1 b))))
      · rw [j.rootSides.2.2.1]
        exact (Chart.inAppend _ _ _).mpr (.inr (two_enter _ 2 3 b))
  | some w =>
    by_cases t : j.leadBit w s=i
    · subst i
      simp only [channel,↓reduceIte]
      exact (Chart.inAppend _ _ _).mpr (.inl ((Chart.inAppend _ _ _).mpr
        (.inr (two_enter _ 6 5 b))))
    · have h : (!j.leadBit w s)=i := by cases i <;> simp_all
      simp only [channel,t,↓reduceIte]
      rw [←h]
      exact (Chart.inAppend _ _ _).mpr (.inr (two_enter _ 5 7 b))

def strand (e : Edge W) := j.a.edge (.free e)
def upperNo (b : Bool) : Nat := if b then 2 else 3
def lowerNo (b : Bool) : Nat := if b then 0 else 1
def thruNo (b : Bool) : Nat := if b then 1 else 0

theorem star_step (e : Edge W) (b : Bool) :
    j.picture.Seam (j.a.loc (e.1,true),j.channel e.1 true e.2 b)
      ((j.strand e).pos 1,upperNo b)
      ((j.arm e.1 true e.2).socket (middle b)) := by
  have pos := j.long (.free e)
  have h : (j.strand e).pos 0=j.a.loc (e.1,true) := j.good.head _
  refine seam_step (j.good.head_step (.free e)) (j.node_pass _ _ _ _) ?_ ?_
  · unfold pass
    have a : j.near (.free e) 1=side ((j.strand e).pos 1) (j.a.loc (e.1,true)) := by
      rw [←h]
      rfl
    rw [←a]
    unfold strand
    rw [j.atRelay (i:=1) (by decide) pos]
    exact (Chart.inAppend _ _ _).mpr (.inr (two_return _ 2 3 b))
  · unfold strand; rw [j.dyeNode,j.dyeRelay (i:=1) (by decide) pos]
    cases b <;> rfl

def index (e : Edge W) (i : Nat) (b : Bool) : Nat :=
  if i=(j.strand e).len then j.channel (j.d.target e) false (j.d.slot e) b
  else if i=1 then lowerNo b else thruNo b

theorem end_equal (e : Edge W) :
    (j.strand e).pos (j.strand e).len=j.a.loc (j.d.target e,false) := j.good.tail _

theorem one_eq (e : Edge W) (b : Bool) : j.index e 1 b=lowerNo b := by
  have e : 1≠(j.strand e).len := Nat.ne_of_lt (j.long (.free e))
  simp [index,e]

theorem mid_eq {e : Edge W} {i : Nat} (p : 1<i) (h : i<(j.strand e).len) (b : Bool) :
    j.index e i b=thruNo b := by
  simp [index,Nat.ne_of_lt h,show i≠1 by omega]

theorem last_eq (e : Edge W) (b : Bool) :
    j.index e (j.strand e).len b=j.channel (j.d.target e) false (j.d.slot e) b := by simp [index]

theorem arm_dye {e : Edge W} {i : Nat} (p : 0<i) (h : i≤(j.strand e).len) (b : Bool) :
    j.picture.tint ((j.strand e).pos i) (j.index e i b)=j.fColor e false b := by
  by_cases a : i=(j.strand e).len
  · subst i
    rw [j.end_equal,j.last_eq,j.dyeNode]
    rfl
  have t : i<(j.a.edge (.free e)).len := Nat.lt_of_le_of_ne h a
  unfold strand
  rw [j.dyeRelay p t]
  by_cases q : i=1
  · subst i; rw [j.one_eq]; cases b <;> rfl
  · rw [j.mid_eq (by omega) t]
    have c : j.relayTint (.free e) i = fun a => j.fColor e false (decide (a=1)) := by
      match i with
      | 0 => rfl
      | 1 => contradiction
      | _+2 => rfl
    rw [c]
    cases b <;> rfl

theorem arm_out {e : Edge W} {i : Nat} (p : 0<i) (h : i<(j.strand e).len) (b : Bool) :
    j.picture.pass ((j.strand e).pos i) ((j.far (.free e) i).socket (rev (middle b)))
      (j.index e i b) := by
  unfold pass strand
  rw [j.atRelay (e:=.free e) p h]
  by_cases a : i=1
  · subst i
    rw [j.one_eq]
    exact (Chart.inAppend _ _ _).mpr (.inl (two_return _ 0 1 b))
  · have k : 1<i := by omega
    rw [j.mid_eq k h]
    simp only [relay,a,↓reduceIte]
    exact (Chart.inAppend _ _ _).mpr (.inr (two_return _ 1 0 b))

theorem incoming (e : Edge W) :
    j.near (.free e) (j.strand e).len=j.arm (j.d.target e) false (j.d.slot e) := by
  change side ((j.strand e).pos (j.strand e).len) (j.strand e).last=_
  rw [j.end_equal]
  simp only [arm,Bool.false_eq_true,↓reduceIte,j.d.back]
  rfl

theorem arm_in {e : Edge W} {i : Nat} (p : 1<i) (h : i≤(j.strand e).len) (b : Bool) :
    j.picture.pass ((j.strand e).pos i) ((j.near (.free e) i).socket (middle b))
      (j.index e i b) := by
  by_cases a : i=(j.strand e).len
  · subst i
    rw [j.end_equal,j.last_eq,j.incoming]
    exact j.node_pass _ _ _ _
  have k := Nat.lt_of_le_of_ne h a
  have m : i≠1 := by omega
  unfold pass strand
  rw [j.atRelay (e:=.free e) (by omega) k,j.mid_eq p k]
  simp only [relay,m,↓reduceIte]
  exact (Chart.inAppend _ _ _).mpr (.inl (two_enter _ 0 1 b))

theorem arm_seam {e : Edge W} {i : Nat} (p : 0<i) (h : i<(j.strand e).len) (b : Bool) :
    j.picture.Seam ((j.strand e).pos i,j.index e i b)
      ((j.strand e).pos (i+1),j.index e (i+1) b)
      ((j.far (.free e) i).socket (rev (middle b))) := by
  refine seam_step ((j.good.simple (.free e)).step i h) (j.arm_out p h b) ?_
    ((j.arm_dye p (Nat.le_of_lt h) b).trans (j.arm_dye (Nat.succ_pos _) h b).symm)
  rw [Face.rev_rev]
  exact j.arm_in (by omega) h b

theorem arm_link {e : Edge W} {i : Nat} (p : 0<i) (h : i≤(j.strand e).len) (b : Bool) :
    j.picture.Linked ((j.strand e).pos i,j.index e i b)
      (j.a.loc (j.d.target e,false),j.channel (j.d.target e) false (j.d.slot e) b) := by
  have gen (r : Nat) : ∀ u, 0<u → u+r=(j.strand e).len →
      j.picture.Linked ((j.strand e).pos u,j.index e u b)
        (j.a.loc (j.d.target e,false),j.channel (j.d.target e) false (j.d.slot e) b) := by
    induction r with
    | zero =>
      intro u _ s
      simp only [Nat.add_zero] at s
      rw [s,j.end_equal,j.last_eq]
      exact .refl _ _
    | succ r ih =>
      intro u z s
      exact ((j.arm_seam (e:=e) z (by omega) b).link j.checked).trans
        (ih _ (Nat.succ_pos _) (by omega))
  exact gen ((j.strand e).len-i) i p (by omega)

theorem arm_fits {e : Edge W} {i : Nat} (p : 1<i) (h : i≤(j.strand e).len) (b : Bool) :
    j.picture.fits ((j.strand e).pos i) ((j.near (.free e) i).socket (middle b))
      (j.index e i b) := by
  cases i with
  | zero => omega
  | succ i =>
    have l := (j.arm_seam (i:=i) (by omega) h b).symm.localFit.2
    have q : (j.far (.free e) i).opposite=j.near (.free e) (i+1) :=
      (Face.back ((j.good.simple (.free e)).step i h)).symm
    rw [Face.across,q,Face.rev_rev] at l
    exact l

theorem free_fits (v : V W) (s i b : Bool) :
    j.picture.fits (j.a.loc (v,s)) ((j.arm v s i).socket (middle b)) (j.channel v s i b) := by
  cases s
  · let e := j.d.entering v i
    have h := j.arm_fits (e:=e) (i:=(j.strand e).len) (j.long (.free e)) (Nat.le_refl _) b
    rw [j.end_equal,j.incoming,j.last_eq] at h
    simp only [e,j.d.correct,j.d.forward] at h
    exact h
  · exact (j.star_step (v,i) b).localFit.2

theorem star_fits (e : Edge W) :
    j.picture.done ((j.strand e).pos 1) (j.relay (.free e) 1).exits := by
  have inF (b : Bool) := (j.star_step e b).symm.localFit.2
  have outF (b : Bool) := (j.arm_seam (e:=e) (i:=1) (by decide)
    (j.long (.free e)) b).localFit.2
  have q : (j.arm e.1 true e.2).opposite=j.near (.free e) 1 := by
    change _ = side ((j.strand e).pos 1) ((j.strand e).pos 0)
    rw [show (j.strand e).pos 0=j.a.loc (e.1,true) from j.good.head _]
    exact (Face.back (j.good.head_step (.free e))).symm
  simp only [Face.across,q] at inF
  simp only [j.one_eq] at outF
  exact done_append.mpr ⟨done_two.mpr ⟨outF true,outF false⟩,
    done_two.mpr ⟨inF true,inF false⟩⟩

theorem relay_fits (e : Link W) (i : Nat) (p : 0<i) (h : i<(j.a.edge e).len) :
    j.picture.done ((j.a.edge e).pos i) (j.relay e i).exits := by
  cases e with
  | rigid v => exact done_append.mpr ⟨j.bus_out (v:=v) h,j.bus_in p (v:=v) (Nat.le_of_lt h)⟩
  | free e =>
    by_cases a : i=1
    · subst i; exact j.star_fits _
    have u : 1<i := by omega
    have f (b : Bool) := j.arm_fits (e:=e) u (Nat.le_of_lt h) b
    have g (b : Bool) := (j.arm_seam (e:=e) p h b).localFit.2
    simp only [j.mid_eq (e:=e) u h] at f g
    simp only [relay,a,↓reduceIte]
    exact done_append.mpr ⟨done_two.mpr ⟨f false,f true⟩,done_two.mpr ⟨g true,g false⟩⟩

theorem point_fits (v : V W) (s : Bool) :
    j.picture.done (j.a.loc (v,s)) (j.node v s).exits := by
  cases v with
  | none =>
    have p := j.free_fits none s
    cases s
    · exact done_append.mpr ⟨done_two.mpr ⟨p false false,p false true⟩,
        done_two.mpr ⟨p true false,p true true⟩⟩
    · have q := j.rigid_done none true
      rw [j.rootSides.1] at q
      have f := p false
      have g := p true
      rw [j.rootSides.2.1] at f
      rw [j.rootSides.2.2.1] at g
      exact done_append.mpr ⟨done_append.mpr ⟨q,done_two.mpr ⟨f false,f true⟩⟩,
        done_two.mpr ⟨g false,g true⟩⟩
  | some w =>
    have q : j.picture.done (j.a.loc (some w,s)) (socketBank (j.rigidSide (some w) s) s) := by
      cases s <;> exact j.rigid_done _ _
    have f (b : Bool) := j.free_fits (some w) s (j.leadBit w s) b
    have g (b : Bool) := j.free_fits (some w) s (!j.leadBit w s) b
    have u : j.leadBit w s≠(!j.leadBit w s) := by cases j.leadBit w s <;> decide
    simp only [channel,↓reduceIte,u] at f g
    exact done_append.mpr ⟨done_append.mpr ⟨q,done_two.mpr ⟨f false,f true⟩⟩,
      done_two.mpr ⟨g false,g true⟩⟩

theorem paired : j.picture.Paired := by
  refine j.siteCases (R:=fun b => j.picture.done b (j.picture.tile b).exits) ?_ ?_ ?_ ?_
  · intro b e
    rw [e]
    intro p i k
    contradiction
  · dsimp only
    rw [j.atBase]
    have q := j.rigid_done none false
    rw [j.rootSides.2.2.2] at q
    exact q
  · intro v s
    rw [j.atNode]
    exact j.point_fits _ _
  · intro e i p h
    rw [j.atRelay p h]
    exact j.relay_fits _ _ p h

#print axioms paired
end Tiles.Job

