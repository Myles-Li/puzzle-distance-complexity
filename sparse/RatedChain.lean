-- 每个终点的一串清理区间可共用同一批窗口。
import sparse.RatedSupply
namespace RatedLine
open TimedDrain BinaryPrefix
variable {k L b i j c t m h x y u v a z r p q lo hi : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest} {T : Table}

theorem dyadic_tag (tags : Arranged T s h) (block : Block h x y) (yk : y≤k) :
    ∀ p, s.wall x≤p → p<s.wall y → s.wall y ∈ T p := by
  have g := gap block
  intro p openX endY
  obtain ⟨q,xq,qy,w⟩ := locate s (by omega) openX endY yk
  rw [tags p q w]
  obtain ⟨v,vh,u,_,ex,ey⟩ := block
  rw [ey]
  exact shortMem vh (by omega) (by omega)

theorem first_tag (tags : Arranged T s h) (hk : 1≤k) :
    ∀ p, s.first≤p → p<s.wall 1 → s.wall 1 ∈ T p := by
  intro p low high
  have q : Region s 0 p := ⟨hk,Nat.le_trans s.firstOK.1 low,high⟩
  rw [tags _ _ q]
  exact shortMem (v:=0) (u:=0) (Nat.zero_le h) (by decide) (by decide)

theorem last_tag (tags : Arranged T s h) (ik : i<k) :
    ∀ p, s.wall i≤p → p<s.dest i → s.dest i ∈ T p := by
  intro p low high
  have q : Region s i p := ⟨ik,low,Nat.lt_trans high (s.lastOK _ ik).2⟩
  rw [tags _ _ q]
  exact List.mem_cons.mpr (Or.inl rfl)

theorem enough (pos : 0<b) (xp : 0<x) (uy : y≤2*x) (jl : j≤y)
    (can : 6*b≤(k-y)*c) :
    2*(1+j*b) ≤ x*((k-y)*c) := by
  have a := Nat.mul_le_mul_right b (show j≤2*x by omega)
  have n := Nat.mul_pos xp pos
  have z := Nat.mul_le_mul_left x can
  rw [Nat.mul_assoc] at a
  rw [Nat.mul_left_comm x 6] at z
  omega

def rounds (h : Nat) := 2*h+2

structure Batch (s : Strip k L b) (e : Spec) (d : Dest) (T : Table)
    (lo hi h c r : Nat) : Prop where
  tags : Arranged T s h
  entry : ∀ j, lo≤j → j<hi → s.first≤d j → s.first≤e j
  slot : Window e lo hi hi (rounds h*r) T
  full : ∀ t, t<rounds h → Plenty s e d (hi+t*r) r c

theorem Batch.window (w : Batch s e d T lo hi h c r) (lt : t<rounds h) :
    Window e lo hi (hi+t*r) r T := by
  intro j hj ht
  have z := Nat.mul_le_mul_right r (show t+1≤rounds h from lt)
  rw [Nat.succ_mul] at z
  have nz := Nat.zero_le (t*r)
  exact w.slot j (by omega) (by omega)

theorem from_first (w : Batch s e d T lo hi h c r) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) :
    Passage e d L lo hi s.left (hi+1*r) (s.wall 1) := by
  have f : s.left<s.first := by have := s.firstOK.1;rw [s.head] at this;omega
  have start := Passage.start (d:=d) (s:=e) (L:=L) f w.entry
  have low := first_supply (w.full 0 (by unfold rounds;omega)) (by omega)
  have high := s.width 1 (by omega)
  rw [Nat.one_mul] at high
  have z := Nat.mul_le_mul_right c (show k-(i+1)≤k-1 by omega)
  rw [Nat.one_mul]
  rw [Nat.zero_mul,Nat.add_zero] at low
  have use := w.window (t:=0) (by unfold rounds;omega)
  rw [Nat.zero_mul,Nat.add_zero] at use
  exact .extend start (Nat.le_of_lt s.firstOK.2) (s.inRange (show 1<k by omega)).1
    use (first_tag w.tags (by omega)) (by omega)

theorem march (w : Batch s e d T lo hi h c r) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) (chain : Chain h x m) (xi : x≤i) (mh : m≤2*h) :
    Passage e d L lo hi s.left (hi+(m+1)*r) (s.wall x) := by
  induction chain with
  | start => exact from_first w pos ik can ip
  | @next x y t _ block ih =>
    obtain ⟨xp,xy,ys⟩ := gap block
    have earlier := ih (by omega) (by omega)
    have th : t+1<rounds h := by unfold rounds;omega
    have high := s.width y (by omega)
    have low := wall_supply (x:=x) (y:=y) (w.full (t+1) th) (by omega) (by omega)
    have z := Nat.mul_le_mul_right c (show k-(i+1)≤k-y by omega)
    have big := enough (x:=x) (y:=y) pos xp ys (Nat.le_refl y) (Nat.le_trans can z)
    rw [Nat.succ_mul (t+1) r,←Nat.add_assoc]
    exact .extend earlier (s.weak (by omega) (by omega)) (s.inRange (by omega)).1
      (w.window th) (dyadic_tag w.tags block (by omega)) (by omega)

theorem to_goal (w : Batch s e d T lo hi h c r) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) (kh : k≤2^h) :
    ∃ t, t≤hi+rounds h*r ∧ Passage e d L lo hi s.left t (s.dest i) := by
  obtain ⟨m,mh,chain⟩ := binary h i ip (Nat.le_trans (Nat.le_of_lt ik) kh)
  have u := march w pos ik can ip chain (Nat.le_refl _) mh
  have th : m+1<rounds h := by unfold rounds;omega
  have high := s.width (i+1) ik
  have last := s.lastOK i ik
  have low := last_supply (w.full (m+1) th) ik
  have big := enough (x:=i) (y:=i+1) pos ip (by omega) (Nat.le_refl (i+1)) can
  have lim := Nat.mul_le_mul_right r (show m+1+1≤rounds h from th)
  rw [Nat.succ_mul (m+1)] at lim
  exact ⟨hi+(m+1)*r+r,by omega,.extend u last.1 (s.inRange ik).2 (w.window th)
    (last_tag w.tags ik) (by omega)⟩

#print axioms to_goal
end RatedLine
