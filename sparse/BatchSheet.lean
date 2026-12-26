-- 期限小段转为名义事件下标，给出无冲突的登记表，并核算窗口等级总数。
import sparse.BatchClock
namespace RatedLine
open TimedDrain
variable {p k J H h D d i q a w t : Nat} {s : Spec} {T : Table}

def clock (a J w d : Nat) := a+(J-d)*w
def tick (a J w h p : Nat) := clock a J w (tail h p)

theorem clock_zero (a J w : Nat) : clock a J w 0=a+J*w := by simp [clock]
theorem clock_low (a J w d : Nat) : a≤clock a J w d := Nat.le_add_right _ _
theorem clock_high (a J w d : Nat) : clock a J w d≤a+J*w :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
theorem earlier (low : i≤p) : tick a J w h p ≤ tick a J w h i :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (tail_le i low) J)) _

theorem mark_step (room : tail h (p+1)≤J) :
    tick a J w h (p+1) + rounds h*(2^p*w) = tick a J w h p := by
  have e := tail_step h p
  have nn := Nat.zero_le (rounds h*2^p)
  have q : J-tail h (p+1) + rounds h*2^p = J-tail h p := by omega
  unfold tick clock
  rw [Nat.add_assoc,←Nat.mul_assoc,←Nat.add_mul,q]

def stampAt (a J w h p : Nat) (t : Nat) :=
  tick a J w h (p+1)≤t ∧ t<tick a J w h p

theorem distinct_mark (u : stampAt a J w h p t) (v : stampAt a J w h q t) : p=q := by
  unfold stampAt at u v
  by_cases low : p<q
  · have e := earlier (a:=a) (J:=J) (w:=w) (h:=h) (i:=p+1) (p:=q) low
    omega
  by_cases high : q<p
  · have e := earlier (a:=a) (J:=J) (w:=w) (h:=h) (i:=q+1) (p:=p) high
    omega
  omega

noncomputable def mark (a J w h p t : Nat) : Nat := by
  let _ := Classical.propDecidable (∃ q, q<p ∧ stampAt a J w h q t)
  exact if r : ∃ q, q<p ∧ stampAt a J w h q t then tick a J w h (r.choose+1) else a

theorem mark_in (qp : q<p) (r : stampAt a J w h q t) :
    mark a J w h p t=tick a J w h (q+1) := by
  have e : ∃ v, v<p ∧ stampAt a J w h v t := ⟨q,qp,r⟩
  rw [mark,dif_pos e,distinct_mark e.choose_spec.2 r]

theorem mark_initial (before : t<tick a J w h p) : mark a J w h p t=a := by
  have u : ¬∃ v, v<p ∧ stampAt a J w h v t := by
    rintro ⟨v,vp,o,_⟩
    exact Nat.not_le_of_gt before (Nat.le_trans (earlier vp) o)
  rw [mark,dif_neg u]

def Sheet (s : Spec) (a J w h p : Nat) (T : Table) :=
  ∀ i, a≤i → i<a+J*w → s.lo i=a ∧ s.hi i=mark a J w h p i ∧ s.tags i=T

theorem Sheet.later (e : Sheet s a J w h p T) : Later s a (J*w) := by
  intro t hi lt
  rw [(e t hi lt).1]
  exact Nat.le_refl _

theorem Sheet.window (e : Sheet s a J w h p T) (room : tail h p≤J) (qp : q<p) :
    Window s a (tick a J w h (q+1)) (tick a J w h (q+1)) (rounds h*(2^q*w)) T := by
  intro t lo hi
  rw [mark_step (Nat.le_trans (tail_le (q+1) qp) room)] at hi
  have eq := e t (Nat.le_trans (clock_low _ _ _ _) lo)
    (Nat.lt_of_lt_of_le hi (clock_high _ _ _ _))
  rw [mark_in qp (show stampAt a J w h q t from ⟨lo,hi⟩)] at eq
  exact eq

def grades (h : Nat) := (h+1)*(h+4)

theorem Sheet.windowGrades (e : Sheet s a J w h p T) (room : tail h p≤J) (ph : p≤h)
    (limit : ∀ x, (T x).length≤h+2) :
    ∃ q, q≤grades h ∧ Segments s a (J*w) q := by
  have bd : ∀ i, 2+(T i).length ≤ h+4 := by intro i;have := limit i;omega
  have g : ∀ r, r≤p →
      Segments s a ((J-tail h (p-r))*w) ((r+1)*(h+4)) := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [Nat.sub_zero,Nat.one_mul]
      have pad : Window s a a (a+0) ((J-tail h p)*w) T := by
        intro t lo hi
        rw [Nat.add_zero] at lo hi
        have old := e t lo (Nat.lt_of_lt_of_le hi (clock_high _ _ _ _))
        rw [mark_initial (show t<tick a J w h p from hi)] at old
        exact old
      have x := Segments.next (.nil a) pad bd
      simpa only [Nat.zero_add] using x
    | succ r ih =>
      intro rp
      let q := p-(r+1)
      have eq : p-r=q+1 := by dsimp only [q];omega
      have old := ih (by omega)
      rw [eq] at old
      have add := Segments.next old (e.window room (show q<p by dsimp only [q];omega)) bd
      have u := mark_step (a:=a) (w:=w)
        (Nat.le_trans (tail_le (q+1) (show q+1≤p by dsimp only [q];omega)) room)
      unfold tick clock at u
      rw [Nat.add_assoc] at u
      rw [Nat.add_left_cancel u] at add
      rw [Nat.succ_mul (r+1)]
      exact add
  have done := g p (Nat.le_refl _)
  rw [Nat.sub_self,tail_zero,Nat.sub_zero] at done
  exact ⟨_,Nat.mul_le_mul_right _ (show p+1≤h+1 by omega),done⟩

#print axioms Sheet.windowGrades
end RatedLine
