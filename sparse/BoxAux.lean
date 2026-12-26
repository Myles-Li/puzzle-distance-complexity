-- 箱内交换与跨线备用点的具体位置。无障碍棋盘允许临时扰动窗口内其他格。
import sparse.GridMap
namespace SharedGrid
open SlideCore SharedLine SlideNet

variable {n k i j a b x y D : Nat} {p q r : Cell}

theorem same_box_near (hk : 13 ≤ k) (eq : box k p = box k q) : dist p q ≤ 2*k := by
  have x : p.1/k = q.1/k := congrArg Prod.fst eq
  have y : p.2/k = q.2/k := congrArg Prod.snd eq
  have a := Nat.mod_add_div p.1 k
  have b := Nat.mod_add_div p.2 k
  rw [x] at a
  rw [y] at b
  have l := Nat.mod_add_div q.1 k
  have m := Nat.mod_add_div q.2 k
  have hp : 0 < k := by omega
  have xa := Nat.mod_lt p.1 hp
  have xb := Nat.mod_lt p.2 hp
  have ya := Nat.mod_lt q.1 hp
  have yb := Nat.mod_lt q.2 hp
  unfold dist; omega

theorem triangle (p q r : Cell) : dist p r ≤ dist p q + dist q r := by
  unfold dist; omega

def frame (n D : Nat) (p : Cell) : Cell :=
  (min (p.1-D) (n-(2*D+1)), min (p.2-D) (n-(2*D+1)))

theorem frame_fits (d : 2 ≤ D) (h : 2*D+1 ≤ n) (p : Cell) :
    fits n (frame n D p) (2*D+1) (2*D+1) := by
  simp only [fits,frame]
  omega

theorem frame_in (w : 2*D+1 ≤ n) (h : inside n q) (l : dist p q ≤ D) :
    within (frame n D p) (2*D+1) (2*D+1) q := by
  unfold inside at h
  unfold dist at l
  simp only [within,frame]
  omega

def reserve (k : Nat) (p : Cell) (d : Nat) : Cell :=
  (block k (p.1/k) 0,block k (p.2/k) d)

theorem safe_reserved (hk : 13 ≤ k) (p : Cell) (hd : D ≤ 2) :
    ¬Safe k (reserve k p D) := by
  intro h
  simp only [Safe,Core,stripe,reserve,bmod (show 0 < k by omega),bmod (show D < k by omega)] at h
  simp at h
  omega

theorem reserve_prop (hk : 13 ≤ k) (hn : k*k ≤ n) (cp : Core k p) (hd : D ≤ 2) :
    inside n (reserve k p D) ∧ dist p (reserve k p D) ≤ 2*k := by
  have e := cp.boxed hk
  change p.1/k < k ∧ p.2/k < k at e
  constructor
  · exact ⟨Nat.lt_of_lt_of_le (bgrow e.1 (by omega : 0 < k)) hn,
     Nat.lt_of_lt_of_le (bgrow e.2 (by omega : D < k)) hn⟩
  · apply same_box_near hk
    simp only [box,reserve,bdiv (show 0 < k by omega),bdiv (show D < k by omega)]

def localSize (k : Nat) := 2*(4*k+5)

theorem box_aux3 (hk : 13 ≤ k) (hn : k*k ≤ n) (cp : Core k p)
    (iq : inside n q) (ir : inside n r) (eq : box k p = box k q) (near : dist r q ≤ 2) :
    Aux3 n (Safe k) r q p (localSize k) := by
  have big := Nat.mul_le_mul_right k hk
  have w : 2*(2*k+2)+1 ≤ n := by omega
  have d := same_box_near hk eq
  have a := reserve_prop hk hn cp (by omega : 0 ≤ 2)
  have b := reserve_prop hk hn cp (by omega : 1 ≤ 2)
  have rr := triangle p q r
  rw [dist_symm r q] at near
  refine ⟨_,_,_,reserve k p 0,reserve k p 1,frame_fits (by omega : 2 ≤ 2*k+2) w p,
    by unfold localSize;omega, frame_in w ir (by omega : dist p r ≤ 2*k+2),
    frame_in w iq (by omega : dist p q ≤ 2*k+2),
    frame_in w (cp.valid hn) (by unfold dist;omega : dist p p ≤ 2*k+2),
    frame_in w a.1 (by omega : dist p (reserve k p 0) ≤ 2*k+2),
    frame_in w b.1 (by omega : dist p (reserve k p 1) ≤ 2*k+2),
    safe_reserved hk p (by omega),safe_reserved hk p (by omega),?_⟩
  intro e
  have u := congrArg Prod.snd e
  simp [reserve,block] at u
  omega

theorem box_aux (hk : 13 ≤ k) (hn : k*k ≤ n) (cp : Core k p)
    (iq : inside n q) (eq : box k p = box k q) :
    Aux n (Safe k) p q (localSize k) := by
  obtain ⟨o,h,w,u,v,fit,size,_,hq,hp,rest⟩ :=
    box_aux3 hk hn cp iq iq eq (by unfold dist;omega)
  exact ⟨o,h,w,u,v,fit,size,hp,hq,rest⟩

