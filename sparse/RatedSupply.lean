-- 由逐对严格跨箱事件数推出每条区间链所需的完整覆盖次数。
import sparse.RatedTags
namespace RatedLine
open TimedDrain
open SharedLine (total total_mono total_const total_change total_add total_mul one_sparse)
variable {k L b i j c t m h x y u v a z r p q : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest}

def flight (s : Strip k L b) (e : Spec) (d : Dest) (u v t : Nat) :=
  if s.wall u ≤ e t ∧ e t < s.wall (u+1) ∧ s.wall v ≤ d t ∧ d t < s.wall (v+1) ∧
      (u=0 → e t=s.first) then 1 else 0

def Plenty (s : Strip k L b) (e : Spec) (d : Dest) (a r c : Nat) :=
  ∀ i j, i<j → j<k → c ≤ span a r (flight s e d i j)

theorem single_hit (ok : u<k) (vk : v<k)
    (hit : 0 < flight s e d u v t) :
    Region s u (e t) ∧ Region s v (d t) ∧ (u=0 → e t=s.first) := by
  unfold flight at hit
  split at hit
  · rename_i w
    exact ⟨⟨ok,w.1,w.2.1⟩,⟨vk,w.2.2.1,w.2.2.2.1⟩,w.2.2.2.2⟩
  omega

def rect (s : Strip k L b) (e : Spec) (d : Dest) (x y t : Nat) :=
  total x fun i => total (k-y) fun j => flight s e d i (y+j) t

theorem rect_one (xy : x≤y) (yk : y≤k) :
    rect s e d x y t ≤ 1 ∧
    (0<rect s e d x y t → ∃ i j, i<x ∧ y≤j ∧ j<k ∧
      Region s i (e t) ∧ Region s j (d t) ∧ (i=0 → e t=s.first)) := by
  let f := fun i => total (k-y) fun j => flight s e d i (y+j) t
  have witness : ∀ i, i<x → 0<f i → ∃ j, y≤j ∧ j<k ∧
      Region s i (e t) ∧ Region s j (d t) ∧ (i=0 → e t=s.first) := by
    intro i ix hit
    apply Classical.byContradiction
    intro no
    have z : f i=0 := by
      refine Eq.trans (total_change _ ?_) (SharedLine.zero_total _)
      intro j hj
      by_cases p : 0<flight s e d i (y+j) t
      · exact False.elim (no ⟨y+j,by omega,by omega,single_hit (by omega) (by omega) p⟩)
      omega
    omega
  constructor
  · apply one_sparse
    · intro i ix
      apply one_sparse
      · intro j _;unfold flight;split <;>omega
      intro a b ha hb posa posb
      have wa := single_hit (by omega) (by omega) posa
      have wb := single_hit (by omega) (by omega) posb
      have := unique_region wa.2.1 wb.2.1
      omega
    intro i j ix jx p q
    obtain ⟨_,_,_,u,_⟩ := witness i ix p
    obtain ⟨_,_,_,v,_⟩ := witness j jx q
    exact unique_region u v
  intro active
  apply Classical.byContradiction
  intro no
  have z : rect s e d x y t=0 := by
    refine Eq.trans (total_change _ ?_) (SharedLine.zero_total _)
    intro i hi
    change f i=0
    by_cases p : 0<f i
    · obtain ⟨j,hj⟩ := witness i hi p
      exact False.elim (no ⟨i,j,hi,hj⟩)
    omega
  omega

theorem rect_supply (h : Plenty s e d a r c) (xy : x≤y) (yk : y≤k)
    (fits : ∀ i j, i<x → y≤j → j<k → ∀ t, Region s i (e t) → Region s j (d t) →
      (i=0 → e t=s.first) → p≤q → e t≤p ∧ q≤d t)
    (pq : p≤q) : x*((k-y)*c) ≤ supply e d p q a r := by
  have low : x*((k-y)*c) ≤ span a r (rect s e d x y) := by
    unfold rect
    rw [span_flip a r x (fun t i => total (k-y) (fun j => flight s e d i (y+j) t)),
      ←total_const x ((k-y)*c)]
    apply total_mono
    intro i ix
    rw [span_flip a r (k-y) (fun t j => flight s e d i (y+j) t),←total_const (k-y) c]
    apply total_mono
    intro j jk
    exact h i (y+j) (by omega) (by omega)
  refine Nat.le_trans low (total_mono _ ?_)
  intro j _
  obtain ⟨one,hit⟩ := rect_one (s:=s) (e:=e) (d:=d) (t:=a+j) xy yk
  by_cases yes : 0<rect s e d x y (a+j)
  · obtain ⟨i,u,ix,yu,uk,ri,ru,f⟩ := hit yes
    rw [if_pos (fits i u ix yu uk _ ri ru f pq)]
    exact one
  exact Nat.le_trans (Nat.le_of_not_gt yes) (Nat.zero_le _)

theorem first_supply (h : Plenty s e d a r c) (ik : 1≤k) :
    (k-1)*c ≤ supply e d s.first (s.wall 1) a r := by
  rw [←Nat.one_mul ((k-1)*c)]
  apply rect_supply h (Nat.le_refl _) ik _ (Nat.le_of_lt s.firstOK.2)
  intro i j ix yj jk t _ dj fst _
  exact ⟨Nat.le_of_eq (fst (by omega)), Nat.le_trans (s.weak yj (by omega)) dj.2.1⟩

theorem wall_supply (h : Plenty s e d a r c) (xy : x≤y) (yk : y≤k) :
    x*((k-y)*c) ≤ supply e d (s.wall x) (s.wall y) a r := by
  apply rect_supply h xy yk _ (s.weak xy yk)
  intro i j ix yj jk t si dj _ _
  exact ⟨Nat.le_trans (Nat.le_of_lt si.2.2) (s.weak ix (by omega)),
    Nat.le_trans (s.weak yj (by omega)) dj.2.1⟩

theorem last_supply (h : Plenty s e d a r c) (ik : i<k) :
    i*((k-(i+1))*c) ≤ supply e d (s.wall i) (s.dest i) a r := by
  apply rect_supply h (Nat.le_succ i) ik _ (s.lastOK i ik).1
  intro u j ux yj jk t si dj _ _
  exact ⟨Nat.le_trans (Nat.le_of_lt si.2.2) (s.weak ux (by omega)),
    Nat.le_trans (Nat.le_of_lt (s.lastOK i ik).2) (Nat.le_trans (s.weak yj (by omega)) dj.2.1)⟩

#print axioms first_supply
#print axioms wall_supply
#print axioms last_supply
end RatedLine
