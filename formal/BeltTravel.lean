-- SPDX-License-Identifier: MIT
import BeltRank

/-! 相邻三行带之间的接入线、出带线，及档案格的保护。 -/
open ClearRows OptimalSearch Parking
namespace Belt
variable {T : Type} {d : Data T} {x y z : Box T} {a u w c r j v : Int}
  {q m k : Nat}

def across (x : Box T) (a v u w : Int) : Box T :=
  (fun i => push a v u w (x.1 i), (a,w))

theorem bridge (ok : Solid d.n x) (start : x.2=(a,u))
    (dir : (v=1 ∧ u≤w) ∨ (v= -1 ∧ w≤u)) (dest : InBoard d.n (a,w)) :
    Paid d x (across x a v u w) d.n d.n 1 := by
  obtain ⟨y,paid,blank,act⟩ := line ok start dir dest (free:=false) (by simp [Guard])
  have e : y = across x a v u w := Prod.ext (funext act) blank
  rw [← e]
  have valid := ok.1.blank
  rw [start] at valid
  simp only [InBoard] at valid dest
  exact paid.widen (by omega) (by simp [lasts]; omega) (by decide)

def descend (x : Box T) (a : Int) : Nat → Box T
  | 0 => x
  | m+1 => next (descend x a m) (a+m+1,1)

theorem down_blank (b : x.2=(a,1)) (m : Nat) :
    (descend x a m).2 = (a+m,1) := by
  cases m
  · simp [descend,b]
  · simp [descend,next]; omega

theorem down_fixed (x : Box T) (a : Int) (m : Nat) (i : T)
    (h : (x.1 i).2 ≠ 1) : (descend x a m).1 i = x.1 i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [descend,next,scatter,ih]
    rw [if_neg (by intro e; apply h; rw [e])] 

theorem down (ok : Solid d.n x) (b : x.2=(a,1)) (valid : a+m ≤ d.n) :
    Paid d x (descend x a m) m m 0 := by
  have hold := ok.1.blank
  rw [b] at hold
  simp only [InBoard] at hold
  induction m with
  | zero => exact stay d ok
  | succ m ih =>
    have tail := ih (by omega)
    rw [descend]
    apply tail.trans (j:=0)
    apply vertical_step tail.solid
    · simp only [InBoard]; omega
    · rw [down_blank b]
      exact .inr ⟨rfl,.inl rfl⟩
    · rw [down_blank b]

theorem from_fixed (ok : Solid d.n x) (good : Solid d.n y) {p : P} (ne : x.2 ≠ p)
    (keep : ∀ i, x.1 i = p → y.1 i = p) {i : T} (eq : y.1 i=p) : x.1 i=p := by
  have legal := good.1.labeled i
  rw [eq] at legal
  obtain ⟨j,hj⟩ := ok.2 p legal (Ne.symm ne)
  rw [good.1.unique i j (eq.trans (keep j hj).symm),hj]

structure Range (d : Data T) (a : Int) (q : Nat) : Prop where
  rows : 2 ≤ a
  last : a+3 ≤ d.n
  start : 1 < d.L
  endp : d.R ≤ d.n
  span : d.R = d.L+4*(q:Int)

theorem Range.legal (r : Range d a q) : LaneOK d a d.L d.R :=
  ⟨r.rows,by have := r.last; omega,by have := r.start; omega,r.endp,Int.le_refl _,Int.le_refl _⟩

def entry (d : Data T) (x : Box T) (a : Int) := across x a 1 1 d.L
def archiveEnd (d : Data T) (x : Box T) (a : Int) (q k : Nat) :=
  finish (entry d x a) a d.L d.R (code d.L q k)
def leave (d : Data T) (x : Box T) (a : Int) (q : Nat) :=
  descend (across x a (-1) (d.L+q) 1) a 3
def band (d : Data T) (x : Box T) (a : Int) (q k : Nat) :=
  leave d (archiveEnd d x a q k) a q

theorem entry_paid (r : Range d a q) (ok : Solid d.n x) (blank : x.2=(a,1)) :
    Paid d x (entry d x a) d.n d.n 1 := by
  have l := r.start
  exact bridge ok blank (.inl ⟨rfl,by omega⟩) (r.legal.cell (by omega) ⟨Int.le_refl _,d.lr⟩)

theorem entry_ready (g : Ready d a d.L d.R x) :
    Ready d a d.L d.R (entry d x a) := by
  intro i
  change Good _ _ _ _ _ (push a 1 1 d.L (x.1 i))
  unfold push
  split
  · rename_i h
    unfold Along at h
    intro lt
    simp only at lt
    omega
  · exact g i

def time (n q : Nat) := n + q*(2*n+3)
def limit (n q : Nat) := time n q + (n+3)
def loss (n q : Nat) := n + q*4 + (n+3)

theorem archive_paid (r : Range d a q) (ok : Solid d.n x) (blank : x.2=(a,1))
    (g : Ready d a d.L d.R x) :
    Paid d x (archiveEnd d x a q k) (time d.n q) (d.n+q*4) 1 := by
  have h := entry_paid r ok blank
  have order : Order d.L d.R (code d.L q k) := by rw [r.span]; exact code_order _ _ _
  have sweep := play order r.legal h.solid rfl (entry_ready g)
  rw [code_length] at sweep
  exact h.trans sweep

theorem leave_paid (r : Range d a q) (ok : Solid d.n x) (blank : x.2=(a,d.L+q)) :
    Paid d x (leave d x a q) (d.n+3) (d.n+3) 1 := by
  have st := r.start
  have b := r.last
  have h := r.rows
  have ret := bridge (v:= -1) (w:=1) ok blank (.inr ⟨rfl,by omega⟩)
    (by simp only [InBoard]; omega)
  exact ret.trans (down ret.solid rfl (m:=3) (by omega))

theorem archive_blank (d : Data T) (x : Box T) (a : Int) (q k : Nat) :
    (archiveEnd d x a q k).2 = (a,d.L+q) := by
  simp [archiveEnd,finish,code_length]

theorem band_paid (r : Range d a q) (ok : Solid d.n x) (blank : x.2=(a,1))
    (g : Ready d a d.L d.R x) :
    Paid d x (band d x a q k) (limit d.n q) (loss d.n q) 2 := by
  have h := archive_paid (k:=k) r ok blank g
  exact h.trans (leave_paid r h.solid (archive_blank _ _ _ _ _))

theorem band_blank (d : Data T) (x : Box T) (a : Int) (q k : Nat) :
    (band d x a q k).2 = (a+3,1) := down_blank rfl 3

end Belt

