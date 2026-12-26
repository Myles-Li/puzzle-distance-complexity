-- 每个微箱只保留线交点右下侧的备用格供横竖线之间的奇偶校正。
import sparse.FrameCorner
namespace Rated
open SlideCore SharedGrid
variable {n N k b R s i j t u x y a r : Nat}

structure Mesh (k b R s : Nat) : Prop where
  rows : 0<k
  residues : 0<R
  pitch : 24≤s
  size : R*s≤b-4

def peg (s a t : Nat) := block s a (8+4*t)

def traces (k b R s x : Nat) :=
  ∃ r a t, r<k ∧ a<R ∧ t<4 ∧ x=block b r (peg s a t)
def guard (k b R s x : Nat) :=
  ∃ y, traces k b R s y ∧ y<x ∧ x≤y+2
def clearSquare (k b R s : Nat) (p : Cell) :=
  ¬(guard k b R s p.1 ∧ guard k b R s p.2)

def Avoid (b s : Nat) (p : Cell) :=
  24≤p.1%(b-4)%s ∨ 24≤p.2%(b-4)%s
def Secured (s : Nat) (z : SlotPlan k b N) :=
  ∀ i, 0<i → i≤N → Avoid b s (z.cell i)

def Grouped (R s : Nat) (f : Axis k b) :=
  ∀ r t, t<4 → ∃ a, a<R ∧ f.wire r t=peg s a t
def Covered (R s : Nat) (p : Plane k b) := Grouped R s p.h ∧ Grouped R s p.v

theorem Mesh.depth (q : Mesh k b R s) : 24≤b-4 := by
  have h := Nat.mul_le_mul_right s q.residues
  rw [Nat.one_mul] at h
  have := q.pitch
  have := q.size
  omega

theorem Mesh.room (q : Mesh k b R s) (aR : a<R) (t4 : t<4) :
    peg s a t+6≤b := by
  have z := Nat.mul_le_mul_right s aR
  rw [Nat.succ_mul] at z
  have := q.pitch
  have := q.size
  have := Nat.zero_le (a*s)
  unfold peg block
  omega

theorem Mesh.trace (q : Mesh k b R s) (tr : traces k b R s x) :
    x+5<k*b ∧ x%b%s=8+4*((x%b%s-8)/4) := by
  obtain ⟨r,a,t,rk,aR,t4,rfl⟩ := tr
  have := q.room aR t4
  have := q.pitch
  constructor
  · exact bgrow rk (show peg s a t+5<b by omega)
  rw [bmod (show peg s a t<b by omega),peg,bmod (show 8+4*t<s by omega)]
  omega

theorem Mesh.guard_hit (q : Mesh k b R s) (h : guard k b R s x) :
    x<k*b ∧ ∃ r a t d, r<k ∧ a<R ∧ t<4 ∧ 0<d ∧ d≤2 ∧ x=block b r (peg s a t+d) := by
  obtain ⟨y,tr,lo,hi⟩ := h
  have := (q.trace tr).1
  refine ⟨by omega,?_⟩
  obtain ⟨r,a,t,rk,aR,t4,eq⟩ := tr
  refine ⟨r,a,t,x-y,rk,aR,t4,by omega,by omega,?_⟩
  unfold block at eq ⊢;omega

theorem Mesh.off (q : Mesh k b R s) (tr : traces k b R s x) :
    ¬guard k b R s x := by
  intro g
  have eq := (q.trace tr).2
  obtain ⟨r,a,t,d,_,aR,t4,dl,dh,e⟩ := (q.guard_hit g).2
  have := q.room aR t4
  have := q.pitch
  have l : peg s a t+d=block s a (8+4*t+d) := by unfold peg block;omega
  rw [e,bmod (show peg s a t+d<b by omega),l,bmod (show 8+4*t+d<s by omega)] at eq
  omega

theorem Mesh.where (q : Mesh k b R s) (f : Axis k b) (g : guard k b R s (place f i)) :
    i%(b-4)%s<24 := by
  obtain ⟨r,a,t,d,_,aR,t4,dl,dh,e⟩ := (q.guard_hit g).2
  have := q.room aR t4
  have := q.pitch
  have z := congrArg (fun x => x%b) e
  dsimp only at z
  rw [(f.index i).2,bmod (show peg s a t+d<b by omega)] at z
  have u := (Rated.rows f (i/(b-4))).near (i%(b-4))
  unfold peg block at z
  let v := i%(b-4)-a*s
  have l : i%(b-4)=block s a v := by unfold block;dsimp only [v];omega
  rw [l,bmod (show v<s by dsimp only [v];omega)]
  dsimp only [v];omega

theorem Mesh.plain (q : Mesh k b R s) (p : Plane k b) {v : Cell} (av : Avoid b s v) :
    clearSquare k b R s (place p.h v.1,place p.v v.2) := by
  rintro ⟨a,d⟩
  rcases av with left|right
  · exact Nat.not_lt_of_ge left (q.where _ a)
  exact Nat.not_lt_of_ge right (q.where _ d)

theorem Grouped.trace {f : Axis k b} (h : Grouped R s f) (rk : r<k) (t4 : t<4) :
    traces k b R s (startRow f r t) := by
  obtain ⟨a,small,e⟩ := h r t t4
  exact ⟨r,a,t,rk,small,t4,by rw [startRow,e]⟩

theorem Mesh.frame (q : Mesh k b R s) (fit : k*b<n)
    {z : SlotPlan k b N} (ok : Secured s z) {p : Plane k b} (u : Covered R s p) :
    Frame n N (full k b) (thinSize k b) (clearSquare k b R s) (z.draw p n) := by
  refine ⟨z.good p fit,?_⟩
  intro i h
  unfold supportSize at h
  by_cases zero : i=0
  · rw [zero,SlotPlan.corner]
    intro c
    have l : n-1<k*b := (q.guard_hit c.1).1
    omega
  by_cases lo : i≤N
  · rw [z.ordinary p (by omega) lo]
    exact q.plain p (ok i (by omega) lo)
  rw [SlotPlan.draw,if_neg zero,Schema.embed]
  change clearSquare k b R s (p.atCell (z.list i))
  have g := z.size h
  unfold SlotPlan.list at g ⊢
  rw [if_neg lo] at g ⊢
  split at g <;> rename_i e
  · rw [if_pos e]
    exact fun t => q.off (u.1.trace g.1 g.2.1) t.1
  rw [if_neg e]
  exact fun t => q.off (u.2.trace g.1 g.2.1) t.2

#print axioms Mesh.frame
end Rated
