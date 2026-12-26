-- SPDX-License-Identifier: MIT
import BeltCost

/-! 一段水平走法对各个数字的精确作用。计费时只把区间外接入和退出算成例外。 -/
open ClearRows OptimalSearch Parking
namespace Belt

variable {T : Type} {d : Data T} {x y z : Box T} {a u v w p : Int}
    {m : Nat} {free : Bool}

def Sign (v : Int) := v=1 ∨ v= -1
def Along (v u w p : Int) := (v=1 ∧ u<p ∧ p≤w) ∨ (v= -1 ∧ w≤p ∧ p<u)
instance (v u w p : Int) : Decidable (Along v u w p) := by unfold Along; infer_instance

def push (a v u w : Int) (p : P) : P :=
  if p.1=a ∧ Along v u w p.2 then (a,p.2-v) else p

def Stride (v : Int) (m : Nat) (u w : Int) :=
  (v=1 ∧ w=u+m) ∨ (v= -1 ∧ w=u-m)

def Guard (d : Data T) (free : Bool) (x : Box T) (a v u w : Int) :=
  free = true → d.L ≤ u ∧ u ≤ d.R ∧ d.L ≤ w ∧ w ≤ d.R ∧
    ∀ i, (x.1 i).1 = a → Along v u w (x.1 i).2 →
      ((v=1 ∧ (d.goal.1 i).2 ≤ d.L) ∨ (v= -1 ∧ d.R ≤ (d.goal.1 i).2))

def lasts (free : Bool) (m : Nat) := if free then 0 else m

theorem push_off {q : P} (away : ¬(q.1=a ∧ Along v u w q.2)) : push a v u w q = q :=
  if_neg away

theorem push_run (q : P) (part : (v=1 ∧ u≤p) ∨ (v= -1 ∧ p≤u)) :
    (if push a v u p q = (a,p+v) then (a,p) else push a v u p q) =
      push a v u (p+v) q := by
  rcases q with ⟨r,c⟩
  simp only [push,Along]
  split <;> simp only [Prod.mk.injEq] <;> split <;> split <;>
    simp only [Prod.mk.injEq,true_and] <;> omega

theorem line_step (ok : Solid d.n y) (b : y.2=(a,p))
    (up : (v=1 ∧ u≤p) ∨ (v= -1 ∧ p≤u))
    (dest : InBoard d.n (a,p+v))
    (act : ∀ i, y.1 i = push a v u p (x.1 i))
    (guarded : Guard d free x a v u (p+v)) :
    Paid d y (next y (a,p+v)) 1 (lasts free 1) 1 := by
  apply charge ok dest
  · rw [b]
    unfold Adj
    simp only [true_and]
    omega
  · cases free with
    | false => exact .inl (by decide)
    | true =>
      obtain ⟨lo,hi,low,high,G⟩ := guarded rfl
      right
      intro i e
      rw [b]
      rw [act] at e
      have q : (x.1 i).1 = a ∧ (x.1 i).2 = p+v := by
        unfold push Along at e
        split at e
        · have := (Prod.mk.inj e).2
          omega
        · rw [e]; exact ⟨rfl,rfl⟩
      have dir := G i q.1 (by unfold Along; omega)
      simp only [true_and]
      omega
  · rw [b]
    exact Nat.le_trans (flatten_lip d p (p+v)).1 (by omega)

theorem line_aux (ok : Solid d.n x) (start : x.2=(a,u)) (str : Stride v m u w)
    (dest : InBoard d.n (a,w)) (g : Guard d free x a v u w) :
    ∃ y, Paid d x y m (lasts free m) m ∧ y.2=(a,w) ∧
      ∀ i, y.1 i = push a v u w (x.1 i) := by
  induction m generalizing w with
  | zero =>
    have e : w=u := by unfold Stride at str; omega
    subst w
    refine ⟨x,by simpa [lasts] using stay d ok,start,?_⟩
    intro i
    exact (push_off (by unfold Along; omega)).symm
  | succ m ih =>
    let p := w-v
    have step : p+v = w := by omega
    have small : Stride v m u p := by unfold Stride at *; omega
    have up : (v=1 ∧ u≤p) ∨ (v= -1 ∧ p≤u) := by unfold Stride at str; omega
    have ip : InBoard d.n (a,p) := by
      have blank := ok.1.blank
      rw [start] at blank
      simp only [InBoard] at blank dest ⊢
      omega
    have gp : Guard d free x a v u p := by
      intro f
      obtain ⟨lo,hi,low,high,G⟩ := g f
      refine ⟨lo,hi,by omega,by omega,?_⟩
      intro i e pos
      exact G i e (by unfold Along at *; omega)
    obtain ⟨y,paid,blank,act⟩ := ih small ip gp
    have one := line_step paid.solid blank up (step.symm ▸ dest) act (step.symm ▸ g)
    refine ⟨next y (a,p+v), (paid.trans one).widen (by omega) ?_ (by omega),by rw [step]; rfl,?_⟩
    · cases free <;> simp [lasts]
    · intro i
      simp only [next,scatter,act i,blank,push_run _ up]
      rw [step]

theorem push_shift (g : Guard d free x a v u w) (i : T) :
    (flatten d (x.1 i).2 - flatten d (push a v u w (x.1 i)).2).natAbs ≤
      lasts free 1 := by
  unfold push
  split
  · rename_i h
    have pos := h.2
    unfold Along at pos
    cases free with
    | false =>
      change _ ≤ 1
      exact Nat.le_trans (flatten_lip d (x.1 i).2 ((x.1 i).2-v)).1 (by omega)
    | true =>
      obtain ⟨lo,hi,low,high,_⟩ := g rfl
      rw [flatten_eq d (by omega),flatten_eq d (by simp only; omega)]
      simp
  · simp

theorem line (ok : Solid d.n x) (start : x.2 = (a,u))
    (dir : (v=1 ∧ u≤w) ∨ (v= -1 ∧ w≤u)) (dest : InBoard d.n (a,w))
    (g : Guard d free x a v u w) :
    ∃ y, Paid d x y (w-u).natAbs (lasts free (w-u).natAbs) (lasts free 1) ∧
      y.2=(a,w) ∧ ∀ i, y.1 i = push a v u w (x.1 i) := by
  have str : Stride v (w-u).natAbs u w := by unfold Stride; omega
  obtain ⟨y,h,b,act⟩ := line_aux ok start str dest g
  exact ⟨y,⟨h.path,fun i => by rw [act i]; exact push_shift g i,h.solid⟩,b,act⟩

#print axioms line
end Belt

