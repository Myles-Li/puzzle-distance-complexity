-- SPDX-License-Identifier: MIT
-- 将任意三层接到逐行实走。每层把最后一条特殊行挂在第零行。
import RectCross
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
namespace Rect
open P
variable {m n k l : Nat} {p q : Board m n}

-- 从末行开始，每条非零行用一次相邻逆置换对。只第零行执行剩余指派。
theorem strip (hm : 2 ≤ m) (hn : 2 ≤ n) (t : Nat) (ht : t<m)
    (A : Fin m → P (Fin n)) (free : ∀ r, t<r.val → A r=1) :
    ∃ p, Short (t*(4*n)) (rows A * (R (zero hm) p).rev) := by
  induction t generalizing A with
  | zero =>
    have eq : rows A=R (zero hm) (A (zero hm)) := by
      apply P.ext; rintro ⟨r,c⟩
      by_cases e : r=zero hm
      · subst r; simp
      have h : 0<r.val := Nat.pos_of_ne_zero (fun f => e (Fin.ext f))
      rw [R_skip _ _ e,rows_apply,free r h]; rfl
    refine ⟨A (zero hm),?_⟩
    rw [eq,cancel_rev]
    exact .empty _
  | succ t ih =>
    let i : Fin m := ⟨t+1,ht⟩
    let u := (rot hm).rev i
    have hu : u.val=t := by
      have h : u.val+1=t+1 := pred_pos hm i (Nat.succ_pos _)
      omega
    let L (r : Fin m) := (if r=i then A i else 1) *
                            (if r=u then (A i).rev else 1)
    have eq : rows L=twin hm i (A i) := rfl
    let B (r : Fin m) := (L r).rev*A r
    have hB : rows B=(twin hm i (A i)).rev*rows A := by
      rw [← eq]; rfl
    have hfree (r : Fin m) (e : t<r.val) : B r=1 := by
      have ne : r≠u := by intro h; subst r; omega
      by_cases hi : r=i
      · subst r; simp [B,L,ne]
      have hr : r.val≠t+1 := fun h => hi (Fin.ext h)
      simp [B,L,ne,hi,free r (by omega)]
    obtain ⟨p,w⟩ := ih (by omega) B hfree
    rw [hB] at w
    have s := (pair_cost hm hn i (A i)).mul w
    rw [assoc _ (rows A),cancel_rev_assoc] at s
    exact ⟨p,s.extend (by rw [Nat.succ_mul t (4*n)]; omega)⟩

-- 任意盘由一个不长的真实词加至多一个不一定合法的换位表示。
-- 最后通过可达路径消去这一换位，未把任意换位作为合法操作。
def Near (k : Nat) (p : Board m n) :=
  Short k p ∨ ∃ x y : Grid m n, x≠y ∧ Short k (p * sw x y)

theorem Near.extend (a : Near k p) (e : k≤l) : Near l p := by
  rcases a with a|⟨x,y,d,w⟩
  · exact Or.inl (a.extend e)
  exact Or.inr ⟨x,y,d,w.extend e⟩

theorem Near.transpose (a : Near k p) : Near k (tr p) := by
  rcases a with a|⟨x,y,d,w⟩
  · exact Or.inl a.transpose
  have r := w.transpose
  rw [tr_mul,tr_sw] at r
  exact Or.inr ⟨x.swap,y.swap,fun e => d (congrArg Grid.swap e),r⟩

theorem Near.left (a : Short k p) (b : Near l q) : Near (k+l) (p*q) := by
  rcases b with b|⟨x,y,d,w⟩
  · exact Or.inl (a.mul b)
  refine Or.inr ⟨x,y,d,?_⟩
  rw [assoc]; exact a.mul w

theorem Near.mul (hm : 2 ≤ m) (hn : 2 ≤ n) (a : Near k p) (b : Near l q) :
    Near (k+l+62*(m*n)) (p*q) := by
  rcases a with a|⟨x,y,d,w⟩
  · exact (Near.left a b).extend (Nat.le_add_right _ _)
  have ne : q.rev x≠q.rev y := fun e => d (q.rev.inj e)
  have move : p*sw x y*q=p*q*sw (q.rev x) (q.rev y) := by
    rw [assoc,sw_pass q,← assoc]
  rcases b with b|⟨u,v,h,z⟩
  · have s := w.mul b
    rw [move] at s
    exact Or.inr ⟨_,_,ne,s.extend (Nat.le_add_right _ _)⟩
  have s := (w.mul z).mul (two_sw hm hn h ne)
  rw [← assoc (p*sw x y) q,move] at s
  let c := sw (q.rev x) (q.rev y)
  let r := sw u v
  have cancel : p*q*c*r*(r*c)=p*q := by
    rw [assoc _ r,← assoc r,show r*r=1 from sw_sq _ _,one_mul,
        assoc,show c*c=1 from sw_sq _ _,mul_one]
  rw [cancel] at s
  exact Or.inl s

theorem one_factor (hm : 2 ≤ m) (hn : 2 ≤ n) (i : Fin m)
    (p : P (Fin n)) (hp : Invol p) : Near (12*n) (R i p) := by
  obtain ⟨a,b,x,y,ep,_,_,_,_⟩ := packet p hp (zero hn)
  have w := comm_cost hm hn i a b
  rw [ep,R_mul,R_sw]
  by_cases e : x=y
  · subst y; simp only [sw_diag,mul_one]; exact Or.inl w
  refine Or.inr ⟨(i,x),(i,y),by simp [e],?_⟩
  rw [assoc,sw_sq,mul_one]
  exact w

theorem radius_rows (hm : 2 ≤ m) (hn : 2 ≤ n) (A : Fin m → P (Fin n)) :
    Near (78*(m*n)) (rows A) := by
  obtain ⟨p,w⟩ := strip hm hn (m-1) (by omega) A (fun r hr => False.elim (by omega))
  obtain ⟨a,b,ep,ha,hb,_,_,_⟩ := factors p (zero hn)
  have h := Near.mul hm hn (one_factor hm hn (zero hm) a ha) (one_factor hm hn (zero hm) b hb)
  rw [← R_mul,← ep] at h
  have near := Near.left w h
  rw [assoc,rev_cancel,mul_one] at near
  apply near.extend
  have bound := Nat.mul_le_mul_right (4*n) (show m-1≤m by omega)
  rw [Nat.mul_left_comm m 4] at bound
  have := n2 hm n
  omega

theorem radius_cols (hm : 2 ≤ m) (hn : 2 ≤ n) (A : Fin n → P (Fin m)) :
    Near (78*(m*n)) (cols A) := by
  rw [Nat.mul_comm m n]
  exact (radius_rows hn hm A).transpose

theorem radius (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Board m n) : Near (358*(m*n)) p := by
  obtain ⟨A,C,B,e⟩ := layer p
  rw [e]
  have w := Near.mul hm hn (radius_rows hm hn C)
    (Near.mul hm hn (radius_cols hm hn B) (radius_rows hm hn A))
  exact w.extend (by omega)

theorem two_balls (hm : 2 ≤ m) (hn : 2 ≤ n) (p : Board m n) :
    Short (389*(m*n)) p ∨ Short (389*(m*n)) (p * href hm hn) := by
  rcases radius hm hn p with h|⟨x,y,e,w⟩
  · exact Or.inl (h.extend (Nat.mul_le_mul_right _ (by decide)))
  have out := w.mul (sw_ref hm hn e)
  rw [assoc,← assoc (sw x y),sw_sq,one_mul] at out
  exact Or.inr (out.extend (by omega))

end Rect
#print axioms Rect.strip
#print axioms Rect.two_balls
