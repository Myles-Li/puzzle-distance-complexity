-- SPDX-License-Identifier: MIT
import HammingPlay

/-! 同步旋转坐标和标签，使标准目标仍为 id，空格变为右下角。 -/
namespace PuzzleLogic
open Physical TileCharge SwitchCost
variable {n s K : Nat} {β : Pos n} {Y : Type}

def flipFin (i : Fin n) : Fin n := ⟨n-1-i.val,by omega⟩
def turn (p : Pos n) : Pos n := (flipFin p.1,flipFin p.2)

@[simp] theorem flip_twice (i : Fin n) : flipFin (flipFin i)=i := Fin.ext (by
  simp only [flipFin]; omega)
@[simp] theorem turn_twice (p : Pos n) : turn (turn p)=p := by simp [turn]

@[simp] theorem turn_same (p q : Pos n) : turn p=turn q ↔ p=q := by
  constructor
  · intro h; simpa using congrArg turn h
  exact congrArg turn

theorem turn_corner (β : Pos n) (h : emb β=(0,0)) : Corner (turn β) := by
  simp [emb] at h
  simp only [Corner,turn,flipFin]
  omega

theorem turn_adj {p q : Pos n} (e : Adj (emb p) (emb q)) :
    Adj (emb (turn p)) (emb (turn q)) := by
  simp only [Adj,emb,turn,flipFin] at *
  omega

def transform (A : Board n) : Board n := fun i => turn (A (turn i))
@[simp] theorem transform_at (A : Board n) (p : Pos n) :
    transform A (turn p)=turn (A p) := by simp [transform]
@[simp] theorem transform_goal (n : Nat) : transform (@id (Pos n))=id := by
  funext p
  exact turn_twice p
@[simp] theorem transform_back (A : Board n) : transform (transform A)=A := by
  funext i
  simp [transform]

theorem transform_trade (A : Board n) (p q : Pos n) :
    transform (trade A p q)=trade (transform A) (turn p) (turn q) := by
  have atPos (i : Pos n) : transform (trade A p q) (turn i)=
      trade (transform A) (turn p) (turn q) (turn i) := by
    rw [transform_at]
    simp only [trade,turn_same,transform_at]
    split
    · rfl
    split <;> rfl
  funext i
  simpa only [turn_twice] using atPos (turn i)

theorem turn_walk {A B : Board n} {p r : Pos n} {qs : List (Pos n)}
    (h : Walk β A p qs B r) :
    Walk (turn β) (transform A) (turn p) (qs.map turn) (transform B) (turn r) := by
  induction h with
  | stop blank => exact .stop (by rw [transform_at,blank])
  | step blank h _ ih =>
    rw [transform_trade] at ih
    exact .step (by rw [transform_at,blank]) (turn_adj h) ih

theorem turn_solve {A : Board n} {qs : List (Pos n)}
    (h : (physical β).valid A qs) :
    (physical (turn β)).valid (transform A) (qs.map turn) := by
  have t := turn_walk (show Walk β A β qs id β from h)
  rw [transform_goal] at t
  exact t

theorem turn_restore {A : Board n} {qs : List (Pos n)}
    (h : (physical (turn β)).valid (transform A) qs) :
    (physical β).valid A (qs.map turn) := by
  simpa only [turn_twice,transform_back] using turn_solve h

variable {R : Bits s → Y → Prop} {d : Bits s → Board n}
theorem Embed.rotate (e : Embed (physical β) R K d) :
    Embed (physical (turn β)) R K (fun z => transform (d z)) := by
  constructor
  · intro z q y v
    obtain ⟨w,h,c⟩ := e.make z q y v
    exact ⟨_,turn_solve h,by simpa [physical] using c⟩
  intro z w h c
  obtain ⟨q,y,u,t⟩ := e.read z (w.map turn) (turn_restore h) (by simpa [physical] using c)
  exact ⟨q,y,u,by simpa [physical] using t⟩

def Engine.rotate (e : Engine (physical β) R K d) :
    Engine (physical (turn β)) R K (fun z => transform (d z)) where
  encode z q y := (e.encode z q y).map turn
  decode z w := e.decode z (w.map turn)
  legal z q y h := ⟨turn_solve (e.legal z q y h).1,by
    simpa [physical] using (e.legal z q y h).2⟩
  bound z w h c := by
    obtain ⟨ok,t⟩ := e.bound z _ (turn_restore h) (by simpa [physical] using c)
    exact ⟨ok,by simpa [physical] using t⟩

def Gates.rotate (g : Gates d) : Gates (fun z => transform (d z)) where
  A i := turn (g.A i)
  B i := turn (g.B i)
  C i := turn (g.C i)
  D i := turn (g.D i)
  diff i := fun h => g.diff _ ((turn_same _ _).mp h)
  ab i := fun h => g.ab _ ((turn_same _ _).mp h)
  bc i := fun h => g.bc _ ((turn_same _ _).mp h)
  ac i := fun h => g.ac _ ((turn_same _ _).mp h)
  a z i := by rw [transform_at,g.a]; split <;> rfl
  b' z i := by rw [transform_at,g.b']; split <;> rfl
  c z i := by rw [transform_at,g.c]; split <;> rfl
  d z i := by rw [transform_at,g.d]
  static p h x y := by
    have ne (q : Pos n) (a : p≠turn q) : turn p≠q :=
      fun e => a (by simpa using congrArg turn e)
    exact congrArg turn (g.static (turn p)
      (fun i => ⟨ne _ (h i).1,ne _ (h i).2.1,ne _ (h i).2.2⟩) x y)

#print axioms turn_corner
#print axioms turn_walk
#print axioms Embed.rotate
#print axioms Engine.rotate
#print axioms Gates.rotate
end PuzzleLogic
