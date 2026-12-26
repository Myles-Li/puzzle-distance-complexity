-- SPDX-License-Identifier: MIT
-- 跟随逆置换逐环访问。每次接圈取剩余目标中行序最小者，接圈总费望远镜相消。
import models.GridPrefix
namespace Freight
open SlideCore SharedLine

variable {n N : Nat} {A : Board} {U V : Cell → Prop} {p a q : Cell}

def rowRank (n : Nat) (p : Cell) := (2*n)*p.1 + p.2

theorem rank_le (hp : inside n p) : rowRank n p ≤ 2*(n*n) := by
  have h := Nat.mul_le_mul_left (2*n) (show p.1+1 ≤ n from hp.1)
  rw [Nat.mul_succ,Nat.mul_assoc] at h
  unfold rowRank
  have := hp.2
  -- 上式左项保留乘法的原括号。
  rw [← Nat.mul_assoc] at h
  rw [← Nat.mul_assoc]
  omega

theorem rank_dist (hp : inside n p) (hq : inside n q) (d : rowRank n p ≤ rowRank n q) :
    rowRank n p + dist p q ≤ rowRank n q := by
  have c := hp.2; have e := hq.2
  unfold rowRank at *
  unfold dist
  rcases Nat.lt_trichotomy p.1 q.1 with h|h|h
  · have cap := Nat.mul_le_mul_left (2*n) (show p.1+1 ≤ q.1 from h)
    rw [Nat.mul_succ] at cap
    -- 单行跨距还需覆盖竖直位移。将行距乘积拆成首步与余步。
    have diff : p.1+1+(q.1-(p.1+1))=q.1 := by omega
    have extra := Nat.mul_le_mul_right (q.1-(p.1+1)) (show 1≤2*n from by omega)
    rw [Nat.one_mul] at extra
    have eq := congrArg (fun x => 2*n*x) diff
    dsimp at eq
    rw [Nat.mul_add,Nat.mul_succ] at eq
    omega
  · rw [h] at d ⊢
    omega
  · have cap := Nat.mul_le_mul_left (2*n) (show q.1+1 ≤ p.1 from h)
    rw [Nat.mul_succ] at cap
    omega

def Image (A : Board) (U : Cell → Prop) (x : Cell) : Prop := ∃ q, U q ∧ A q=x

-- p 是当前端点，a 是本圈闭合时要到达的位置。
structure OpenRing (n : Nat) (A : Board) (U : Cell → Prop) (p a : Cell) (cost : Nat) : Prop where
  valid : ∀ x, U x → inside n x
  here : inside n p
  root : inside n a
  used : ¬ U p
  gone : ¬ Image A U a
  balance : ∀ x, U x ∨ x=p ↔ Image A U x ∨ x=a
  price : cost=0 ∨ (cost ≤ rowRank n a + 2*n ∧ ∀ x, U x → rowRank n a ≤ rowRank n (A x))

theorem open_start (perm : IsBoard n A) (hp : inside n p) :
    OpenRing n A (fun x => inside n x ∧ p≠x) p (A p) 0 := by
  refine ⟨fun _ h => h.1,hp,perm.valid _ hp,fun h => h.2 rfl,?_,?_,Or.inl rfl⟩
  · rintro ⟨q,⟨hq,ne⟩,eq⟩
    exact ne (perm.inj _ _ hp hq eq.symm)
  intro x
  constructor
  · intro e
    have hx : inside n x := e.elim (fun h => h.1) (fun eq => eq.symm ▸ hp)
    obtain ⟨q,hq,eq⟩ := perm.onto _ hx
    by_cases same : p=q
    · subst q; exact Or.inr eq.symm
    exact Or.inl ⟨q,⟨hq,same⟩,eq⟩
  · intro e
    by_cases same : x=p
    · exact Or.inr same
    refine Or.inl ⟨?_,Ne.symm same⟩
    rcases e with ⟨q,⟨hq,_⟩,eq⟩|eq
    · rw [← eq]; exact perm.valid _ hq
    · rw [eq]; exact perm.valid _ hp

variable {cost : Nat}

theorem step_ring (perm : IsBoard n A) (r : OpenRing n A U p a cost) (hq : U q)
    (new : ∀ x, V x ↔ U x ∧ q≠x)
    (follow : A q=p ∨ (p=a ∧ ∀ x, U x → rowRank n (A q) ≤ rowRank n (A x))) :
    ∃ b, OpenRing n A V q b (cost + dist (A q) p) := by
  have old (x) (hx : V x) := ((new x).mp hx).1
  have ok (x) (hx : V x) := r.valid x (old x hx)
  have qq := r.valid q hq
  have used : ¬V q := fun h => ((new q).mp h).2 rfl
  have take (x) : Image A V x ↔ Image A U x ∧ A q≠x := by
    constructor
    · rintro ⟨y,hy,e⟩
      have hold := old _ hy
      exact ⟨⟨y,hold,e⟩,fun t =>
        ((new y).mp hy).2 (perm.inj _ _ qq (r.valid _ hold) (t.trans e.symm))⟩
    · rintro ⟨⟨y,hy,e⟩,ne⟩
      exact ⟨y,(new y).mpr ⟨hy,fun eq => ne (eq.symm ▸ e)⟩,e⟩
  have via (x) : V x ∨ x=q ↔ U x := by
    constructor
    · exact fun e => e.elim (old _) (fun eq => eq.symm ▸ hq)
    intro hx
    by_cases eq : x=q
    · exact Or.inr eq
    exact Or.inl ((new _).mpr ⟨hx,Ne.symm eq⟩)
  rcases follow with eq|⟨eq,least⟩
  · refine ⟨a,ok,qq,r.root,used,fun h => r.gone ((take _).mp h).1,?_,?_⟩
    · intro x
      rw [via,take,eq]
      constructor
      · intro hx
        rcases (r.balance _).mp (Or.inl hx) with hit|t
        · exact Or.inl ⟨hit,fun h => r.used (h.symm ▸ hx)⟩
        exact Or.inr t
      · intro hx
        have nx : x≠p := by
          rcases hx with h|h
          · exact Ne.symm h.2
          intro e
          exact r.gone ⟨q,hq,eq.trans (e.symm.trans h)⟩
        exact ((r.balance _).mpr (hx.imp And.left id)).resolve_right nx
    · rw [eq,show dist p p=0 by simp [dist],Nat.add_zero]
      exact r.price.imp id (fun h => ⟨h.1,fun x hx => h.2 x (old _ hx)⟩)
  · refine ⟨A q,ok,qq,perm.valid _ qq,used,fun h => ((take _).mp h).2 rfl,?_,?_⟩
    · intro x
      rw [via,take]
      constructor
      · intro hx
        by_cases e : x=A q
        · exact Or.inr e
        have hit := (r.balance _).mp (Or.inl hx)
        exact Or.inl ⟨hit.resolve_right (fun t => r.used ((t.trans eq.symm) ▸ hx)),Ne.symm e⟩
      · intro hx
        have hit : Image A U x := hx.elim And.left (fun t => ⟨q,hq,t.symm⟩)
        exact ((r.balance _).mpr (Or.inl hit)).resolve_right
          (fun t => r.gone ((t.trans eq) ▸ hit))
    · refine Or.inr ⟨?_,fun x hx => least x (old _ hx)⟩
      rw [eq,dist_symm]
      rcases r.price with e|h
      · have := dist_cap r.root (perm.valid _ qq); omega
      · have := rank_dist r.root (perm.valid _ qq) (h.2 q hq)
        omega

theorem next_ring (r : OpenRing n A U p a cost) (fresh : ∃ x, U x) :
    ∃ q, U q ∧ (A q=p ∨ (p=a ∧ ∀ x, U x → rowRank n (A q) ≤ rowRank n (A x))) := by
  rcases (r.balance _).mp (Or.inr rfl) with ⟨q,hq,e⟩|e
  · exact ⟨q,hq,Or.inl e⟩
  obtain ⟨q,hq,m⟩ := minimum (fun x => rowRank n (A x)) fresh
  exact ⟨q,hq,Or.inr ⟨e,m⟩⟩

end Freight


