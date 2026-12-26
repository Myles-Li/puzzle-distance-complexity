-- SPDX-License-Identifier: MIT
-- 正交整数格路径的基本原语。纵段向下，横段向右，反向统一用 rev。
import RibbonLayout
set_option maxHeartbeats 600000
namespace RibbonLayout.Path
open TileCharge
variable {p q : Path} {x y z : Int} {u v : Cell} {i j : Nat}

def down (x y z : Int) : Path := ⟨(z-y).toNat,fun i => (x,y+(i:Int))⟩
def right (y x z : Int) : Path := ⟨(z-x).toNat,fun i => (x+(i:Int),y)⟩
def rev (p : Path) : Path := ⟨p.len,fun i => p.pos (p.len-i)⟩
def join (p q : Path) : Path :=
  ⟨p.len+q.len,fun i => if i≤p.len then p.pos i else q.pos (i-p.len)⟩

@[simp] theorem down_start (x y z : Int) : (down x y z).start=(x,y) := by simp [start,down]
theorem down_finish (h : y≤z) : (down x y z).finish=(x,z) := by
  have hs := Int.toNat_of_nonneg (show 0≤z-y by omega)
  simp [finish,down]; omega

theorem down_simple (h : y<z) : (down x y z).Simple := by
  constructor
  · have hs := Int.toNat_of_nonneg (show 0≤z-y by omega)
    simp only [down]; omega
  · intro i _
    simp [down,Adj]; omega
  intro i j _ _ e
  simp [down] at e; omega

theorem down_has (h : y≤z) : (down x y z).Has u ↔ u.1=x ∧ y≤u.2 ∧ u.2≤z := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hs := Int.toNat_of_nonneg (show 0≤z-y by omega)
    simp [down] at hi ⊢; omega
  rintro ⟨a,b,c⟩
  have hs := Int.toNat_of_nonneg (show 0≤z-y by omega)
  have hu := Int.toNat_of_nonneg (show 0≤u.2-y by omega)
  exact ⟨(u.2-y).toNat,by simp [down]; omega,Prod.ext a.symm (by simp [down]; omega)⟩

@[simp] theorem right_start (y x z : Int) : (right y x z).start=(x,y) := by simp [start,right]
theorem right_finish (h : x≤z) : (right y x z).finish=(z,y) := by
  have hs := Int.toNat_of_nonneg (show 0≤z-x by omega)
  simp [finish,right]; omega

theorem right_simple (h : x<z) : (right y x z).Simple := by
  constructor
  · have hs := Int.toNat_of_nonneg (show 0≤z-x by omega)
    simp only [right]; omega
  · intro i _
    simp [right,Adj]; omega
  intro i j _ _ e
  simp [right] at e; omega

theorem right_has (h : x≤z) : (right y x z).Has u ↔ u.2=y ∧ x≤u.1 ∧ u.1≤z := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hs := Int.toNat_of_nonneg (show 0≤z-x by omega)
    simp [right] at hi ⊢; omega
  rintro ⟨a,b,c⟩
  have hs := Int.toNat_of_nonneg (show 0≤z-x by omega)
  have hu := Int.toNat_of_nonneg (show 0≤u.1-x by omega)
  exact ⟨(u.1-x).toNat,by simp [right]; omega,Prod.ext (by simp [right]; omega) a.symm⟩

@[simp] theorem rev_start (p : Path) : p.rev.start=p.finish := by simp [rev,start,finish]
@[simp] theorem rev_finish (p : Path) : p.rev.finish=p.start := by simp [rev,start,finish]
@[simp] theorem rev_has (p : Path) (u : Cell) : p.rev.Has u ↔ p.Has u := by
  constructor
  · rintro ⟨i,_,rfl⟩; exact ⟨p.len-i,Nat.sub_le _ _,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨p.len-i,Nat.sub_le _ _,by simp only [rev]; rw [show p.len-(p.len-i)=i by omega]⟩

theorem Simple.rev (h : p.Simple) : p.rev.Simple := by
  constructor
  · exact h.pos
  · intro i hi
    change i<p.len at hi
    have s := h.step (p.len-(i+1)) (by omega)
    rw [show p.len-(i+1)+1=p.len-i by omega] at s
    simp only [Path.rev,Adj] at s ⊢
    omega
  intro i j hi hj e
  simp only [Path.rev] at hi hj e
  have g := h.inj _ _ (Nat.sub_le _ _) (Nat.sub_le _ _) e
  omega

@[simp] theorem join_len (p q : Path) : (p.join q).len=p.len+q.len := rfl
@[simp] theorem join_start (p q : Path) : (p.join q).start=p.start := by simp [start,join]
theorem join_left (q : Path) (h : i≤p.len) : (p.join q).pos i=p.pos i := by simp [join,h]
theorem join_right (e : p.finish=q.start) (h : p.len≤i) :
    (p.join q).pos i=q.pos (i-p.len) := by
  by_cases f : i=p.len
  · subst i; simpa [join,start,finish] using e
  simp [join,show ¬i≤p.len by omega]

theorem join_finish (e : p.finish=q.start) : (p.join q).finish=q.finish := by
  rw [finish,join_len,join_right e (by omega),Nat.add_sub_cancel_left]; rfl

theorem join_has (e : p.finish=q.start) : (p.join q).Has u ↔ p.Has u ∨ q.Has u := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [join_len] at hi
    by_cases h : i≤p.len
    · exact Or.inl ⟨_,h,(join_left _ h).symm⟩
    exact Or.inr ⟨i-p.len,by omega,(join_right e (by omega)).symm⟩
  rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact ⟨i,by rw [join_len]; omega,join_left _ hi⟩
  exact ⟨p.len+i,by rw [join_len]; omega,by rw [join_right e (by omega),Nat.add_sub_cancel_left]⟩

theorem has_start (p : Path) : p.Has p.start := ⟨0,Nat.zero_le _,rfl⟩
theorem has_finish (p : Path) : p.Has p.finish := ⟨p.len,Nat.le_refl _,rfl⟩

theorem Simple.join (hp : p.Simple) (hq : q.Simple) (e : p.finish=q.start)
    (only : ∀ u, p.Has u → q.Has u → u=p.finish) : (p.join q).Simple := by
  constructor
  · rw [join_len]; have := hp.pos; omega
  · intro i hi
    rw [join_len] at hi
    by_cases f : i<p.len
    · rw [join_left _ (by omega),join_left _ f]; exact hp.step i f
    rw [join_right e (by omega),join_right e (by omega),
      show i+1-p.len=(i-p.len)+1 by omega]
    exact hq.step _ (by omega)
  intro i j hi hj eq
  rw [join_len] at hi hj
  have elim : ∀ a b, a≤p.len → p.len<b → b≤p.len+q.len →
      (p.join q).pos a=(p.join q).pos b → False := by
    intro a b ha hb hq0 ab
    rw [join_left _ ha,join_right e (by omega)] at ab
    have pe := only (p.pos a) ⟨a,ha,rfl⟩ ⟨b-p.len,by omega,ab.symm⟩
    have fe := hq.inj (b-p.len) 0 (by omega) (Nat.zero_le _) (ab.symm.trans (pe.trans e))
    omega
  by_cases h : i≤p.len
  · by_cases k : j≤p.len
    · rw [join_left _ h,join_left _ k] at eq; exact hp.inj _ _ h k eq
    exact False.elim (elim _ _ h (by omega) hj eq)
  by_cases k : j≤p.len
  · exact False.elim (elim _ _ k (by omega) hi eq.symm)
  rw [join_right e (by omega),join_right e (by omega)] at eq
  have g := hq.inj _ _ (by omega) (by omega) eq
  omega

end RibbonLayout.Path
#print axioms RibbonLayout.Path.Simple.join
