-- SPDX-License-Identifier: MIT
-- 从交换增广证明有限正则二分多重图的完美匹配、重复取色和等频配对。
import RectCore
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

namespace Rect
open P
variable {m n d : Nat}

abbrev Mat (n : Nat) := Fin n → Fin n → Nat
def win (W : Mat n) (p : P (Fin n)) (i : Fin n) :=
  if 0 < W i (p i) then 1 else 0
def score (W : Mat n) (p : P (Fin n)) := total n (win W p)
def best (W : Mat n) (p : P (Fin n)) := ∀ q, score W q ≤ score W p

theorem chooseBest (W : Mat n) : ∃ p, best W p := by
  apply maximal (score W) 1 (n*1)
  intro q; apply total_bound
  intro i; unfold win; split <;> omega

-- 换走未匹配行的列。新行必须失去原来的匹配，且最优分数不变。
theorem improve {W : Mat n} {p : P (Fin n)} {i j : Fin n}
    (hp : best W p) (miss : W i (p i)=0) (hit : 0 < W i (p j)) :
    best W (p*sw i j) ∧ W j ((p*sw i j) j)=0 ∧ 0 < W j (p j) := by
  have ne : i≠j := by intro e; subst j; omega
  let q := p*sw i j
  have gain : win W p i=0 ∧ win W q i=1 := by simp [q,win,miss,hit]
  have hpj : win W p j ≤ 1 := by unfold win; split <;> omega
  have eq : score W q + win W p j = score W p + 1 + win W q j := by
    let b (u : Fin n) := if u=j then win W p j else 0
    let c (u : Fin n) := if u=i then 1 else 0
    let d (u : Fin n) := if u=j then win W q j else 0
    have h : total n (fun u => win W q u + b u) =
        total n (fun u => win W p u + c u + d u) := by
      apply total_ext; intro u
      by_cases e : u=i
      · subst u; simp [b,c,d,ne,gain]
      by_cases f : u=j
      · subst u; simp [b,c,d,e,Nat.add_comm]
      simp [b,c,d,e,f,win,q,sw_other e f]
    rw [total_add (win W q) b, total_add (fun u => win W p u + c u) d,
        total_add (win W p) c] at h
    simp only [b,c,d,single] at h
    exact h
  have bound := hp q
  have e : score W p=score W q := by omega
  have f : win W q j=0 := by omega
  have g : win W p j=1 := by omega
  unfold win at f g
  refine ⟨fun r => Nat.le_trans (hp r) (Nat.le_of_eq e), ?_, ?_⟩
  · change W j (q j)=0
    split at f <;> first | contradiction | omega
  split at g <;> first | contradiction | omega

-- 一个固定空列。若另一最优指派把 i 留给它，其他改变过的行必须先可达。
inductive Reach (W : Mat n) (p : P (Fin n)) (a : Fin n) : Fin n → Prop where
  | mk (i : Fin n) (q : P (Fin n)) (opt : best W q) (at0 : q i = p a)
      (bad : W i (q i)=0) (prev : ∀ j, j≠i → q j ≠ p j → Reach W p a j) : Reach W p a i

theorem closed {W : Mat n} {p : P (Fin n)} {a i j : Fin n}
    (hi : Reach W p a i) (edge : 0 < W i (p j)) : Reach W p a j ∧ j≠a := by
  have old := hi
  cases hi with
  | mk _ q opt at0 bad prev =>
    have na : j≠a := by intro e; rw [e,← at0,bad] at edge; omega
    refine ⟨?_,na⟩
    by_cases ij : j=i
    · subst j; exact old
    by_cases hj : q j=p j
    · have good := improve (j:=j) opt bad (hj.symm ▸ edge)
      refine .mk j (q*sw i j) good.1 (by simp [at0]) good.2.1 ?_
      intro r rj moved
      by_cases e : r=i
      · subst r; exact old
      apply prev r e
      simpa only [mul_apply,sw_other e rj] using moved
    exact prev j ij hj

-- 正则矩阵若有空行，则可达行的所有权重都压入少一列，逐列计数矛盾。
theorem regular_match (W : Mat n) (hd : 0 < d)
    (row : ∀ i, total n (W i)=d)
    (col : ∀ j, total n (fun i => W i j)=d) :
    ∃ p : P (Fin n), ∀ i, 0 < W i (p i) := by
  obtain ⟨p,hp⟩ := chooseBest W
  refine ⟨p,?_⟩
  intro a
  by_cases hit : 0 < W a (p a)
  · exact hit
  have miss : W a (p a)=0 := by omega
  let S := Reach W p a
  let _ : DecidablePred S := fun i => Classical.propDecidable (S i)
  have sa : S a := Reach.mk a p hp rfl miss (fun _ _ h => False.elim (h rfl))
  let v (i : Fin n) := if S i then d else 0
  let F (i j : Fin n) := if S i then W i (p j) else 0
  have hrow (i : Fin n) : total n (F i)=v i := by
    by_cases si : S i
    · simp only [F,v,if_pos si,total_reindex,row]
    simp [F,v,si]
  have hcol (j : Fin n) : total n (fun i => F i j) ≤ v j := by
    by_cases sj : S j
    · rw [show v j=d by simp [v,sj], ← col (p j)]
      apply total_le; intro i
      dsimp only [F]; split <;> omega
    have zero (i : Fin n) : F i j=0 := by
      dsimp only [F]; split
      · rename_i si
        by_cases e : 0 < W i (p j)
        · exact False.elim (sj (closed (show Reach W p a i from si) e).1)
        omega
      rfl
    simp [zero,v,sj]
  have ha : total n (fun i => F i a)<v a := by
    have zero (i : Fin n) : F i a=0 := by
      dsimp only [F]; split
      · rename_i si
        by_cases e : 0 < W i (p a)
        · exact False.elim ((closed (show Reach W p a i from si) e).2 rfl)
        omega
      rfl
    simp [zero,v,sa,hd]
  have strict := total_lt (f:=fun j => total n (fun i => F i j)) (g:=v) hcol a ha
  rw [← total_swap F,total_ext _ v hrow] at strict
  exact False.elim (Nat.lt_irrefl _ strict)

-- 每获一色，删去匹配中的一份。行列度同时减一。
theorem color (d : Nat) (W : Mat n) (row : ∀ i, total n (W i)=d)
    (col : ∀ j, total n (fun i => W i j)=d) :
    ∃ p : Fin d → P (Fin n), ∀ i j,
      total d (fun c => if p c i=j then 1 else 0)=W i j := by
  induction d generalizing W with
  | zero =>
    refine ⟨fun _ => 1,?_⟩
    intro i j
    have h := total_le (n:=n) (f:=fun u => if u=j then W i j else 0) (g:=W i)
      (fun u => by by_cases e : u=j; subst u; simp; simp [e])
    rw [single,row] at h
    exact Nat.le_zero.mp h |>.symm
  | succ d ih =>
    obtain ⟨p,hp⟩ := regular_match W (d:=d+1) (by omega) row col
    let M (i j : Fin n) := if p i=j then 1 else 0
    let R (i j : Fin n) := W i j-M i j
    have entry (i j : Fin n) : R i j+M i j=W i j := by
      dsimp only [R]
      apply Nat.sub_add_cancel
      dsimp only [M]; split
      · rename_i he; subst j; exact hp i
      exact Nat.zero_le _
    have rm (i : Fin n) : total n (M i)=1 := by
      have e (j : Fin n) : p i=j ↔ j=p i := eq_comm
      simp only [M,e,single]
    have cm (j : Fin n) : total n (fun i => M i j)=1 := by
      have eq (i : Fin n) : p i=j ↔ i=p.rev j :=
        ⟨fun e => by rw [← e]; simp,fun e => by rw [e]; simp⟩
      simp only [M,eq,single]
    have rr (i : Fin n) : total n (R i)=d := by
      have e := total_ext (fun j => R i j+M i j) (W i) (entry i)
      rw [total_add (R i) (M i),rm,row] at e
      omega
    have rc (j : Fin n) : total n (fun i => R i j)=d := by
      have e := total_ext (fun i => R i j+M i j) (fun i => W i j) (fun i => entry i j)
      rw [total_add (fun i => R i j) (fun i => M i j),cm,col] at e
      omega
    obtain ⟨q,hq⟩ := ih R rr rc
    let Q (c : Fin (d+1)) := if h : c.val < d then q ⟨c.val,h⟩ else p
    have q0 (c : Fin d) : Q c.castSucc=q c := by simp [Q]
    have q1 : Q (Fin.last d)=p := by simp [Q]
    refine ⟨Q,?_⟩
    intro i j
    simp only [total,q0,q1,hq]
    exact entry i j

-- 两列数据的每种值出现次数相同，按值逐项匹配成双射。
theorem hist {A : Type} [DecidableEq A] (f g : Fin n → A)
    (eq : ∀ a, total n (fun i => if f i=a then 1 else 0)=
                total n (fun j => if g j=a then 1 else 0)) :
    ∃ p : P (Fin n), ∀ i, f i=g (p i) := by
  let W (i j : Fin n) := if f i=g j then 1 else 0
  obtain ⟨p,hp⟩ := chooseBest W
  refine ⟨p,?_⟩
  intro a
  by_cases good : f a=g (p a)
  · exact good
  have bad : W a (p a)=0 := by simp [W,good]
  let L (i : Fin n) := if g (p i)=f a then 1 else 0
  let R (i : Fin n) := if f i=f a then 1 else 0
  have h (i : Fin n) : L i ≤ R i := by
    by_cases e : g (p i)=f a
    · have hit : 0 < W a (p i) := by simp [W,e]
      have hw := (improve hp bad hit).2.2
      have he : f i=f a := by
        by_cases d : f i=f a
        · exact d
        simp [W,e,d] at hw
      simp [L,R,e,he]
    simp [L,e]
  have strict := total_lt (f:=L) (g:=R) h a (by simp [L,R,Ne.symm good])
  have he : total n L=total n R :=
    (total_reindex p (fun j => if g j=f a then 1 else 0)).trans (eq (f a)).symm
  rw [he] at strict
  exact False.elim (Nat.lt_irrefl _ strict)

end Rect
#print axioms Rect.regular_match
#print axioms Rect.color
#print axioms Rect.hist
