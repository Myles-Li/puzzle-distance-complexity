-- SPDX-License-Identifier: MIT
-- 有向单圈。编号顺序是数字移动方向，空格逆向走。把任一顶点用作空位时少移一枚数字。
import GeoGate
open ClearRows
namespace Geo.Payer

structure Ring (n : Nat) where
  count : Nat
  positive : 0<count
  point : Nat → XY
  fit : ∀ i, i<count → InBoard n (point i)
  simple : ∀ i j, i<count → j<count → point i=point j → i=j
  link : ∀ i, i<count → Adj (point (if i+1<count then i+1 else 0)) (point i)

namespace Ring
variable {n : Nat} (r : Ring n) {a i j k : Nat} {v : XY}

def next (i : Nat) := if i+1<r.count then i+1 else 0
def roll (a i : Nat) := if a+i+1<r.count then a+i+1 else a+i+1-r.count
def loc (a i : Nat) := r.point (r.roll a i)
def Image (v : XY) := ∃ i, i<r.count ∧ r.point i=v

theorem next_in (i : Nat) : r.next i<r.count := by
  have := r.positive
  unfold next
  split <;> omega

theorem roll_in (ha : a<r.count) (hi : i<r.count) : r.roll a i<r.count := by
  unfold roll
  split <;> omega

theorem roll_end (ha : a<r.count) : r.roll a (r.count-1)=a := by
  unfold roll
  split <;> omega

theorem roll_start (ha : a<r.count) : r.roll a 0=r.next a := by
  unfold roll next
  split <;> omega

theorem roll_next (ha : a<r.count) (hi : i+1<r.count) :
    r.roll a (i+1)=r.next (r.roll a i) := by
  unfold roll next
  split <;> split <;> split <;> omega

theorem roll_unique (ha : a<r.count) (hi : i<r.count) (hj : j<r.count)
    (eq : r.loc a i=r.loc a j) : i=j := by
  have e := r.simple _ _ (r.roll_in ha hi) (r.roll_in ha hj) eq
  unfold roll at e
  split at e <;> split at e <;> omega

theorem roll_hits (ha : a<r.count) (hj : j<r.count) (ne : a≠j) :
    ∃ i, i<r.count-1 ∧ r.roll a i=j := by
  by_cases low : a<j
  · exact ⟨j-a-1,by omega,by unfold roll;split <;> omega⟩
  exact ⟨r.count+j-a-1,by omega,by unfold roll;split <;> omega⟩

-- 从有限编号表查找作用。表与从哪一点切开无关。
def scan : Nat → Flow
  | 0 => unit
  | k+1 => fun v => if v=r.point k then ⟨r.point (r.next k),1⟩ else scan k v

def spin : Flow := r.scan r.count

theorem scan_hit (hi : i<k) (hk : k≤r.count) :
    r.scan k (r.point i)=⟨r.point (r.next i),1⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scan]
    split
    · next eq =>
      rw [r.simple _ _ (by omega) (by omega) eq]
    exact ih (by by_cases e : i=k; · subst i; contradiction
                 omega) (by omega)

theorem hit (hi : i<r.count) : r.spin (r.point i)=⟨r.point (r.next i),1⟩ :=
  r.scan_hit hi (Nat.le_refl _)

theorem scan_free (miss : ¬ r.Image v) (hk : k≤r.count) : r.scan k v=⟨v,0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have diff : v≠r.point k := fun eq => miss ⟨k,by omega,eq.symm⟩
    simp only [scan,if_neg diff,ih (by omega)]

theorem free (miss : ¬ r.Image v) : r.spin v=⟨v,0⟩ := r.scan_free miss (Nat.le_refl _)

theorem cases_on (v : XY) : r.spin v=⟨v,0⟩ ∨
    ∃ i, i<r.count ∧ v=r.point i ∧ r.spin v=⟨r.point (r.next i),1⟩ := by
  by_cases h : r.Image v
  · obtain ⟨i,hi,rfl⟩ := h
    exact .inr ⟨i,hi,rfl,r.hit hi⟩
  exact .inl (r.free h)

-- 从连续编号的高端逆向走到第零项。
def descent (a : Nat) : Nat → Flow
  | 0 => unit
  | k+1 => compose (line (r.loc a (k+1)) (r.loc a k)) (descent a k)

theorem loc_edge (ha : a<r.count) (hi : i+1<r.count) :
    Adj (r.loc a (i+1)) (r.loc a i) := by
  rw [loc,loc,r.roll_next ha hi]
  exact r.link _ (r.roll_in ha (by omega))

theorem descended (ha : a<r.count) (hk : k<r.count) :
    Sound n (r.loc a k) (r.loc a 0) (r.descent a k) := by
  induction k with
  | zero => exact sound_unit _ _
  | succ k ih =>
    rw [descent]
    apply Sound.join (b:=r.loc a k)
    · exact sound_step (r.fit _ (r.roll_in ha (by omega : k<r.count))) (r.loc_edge ha hk)
    exact ih (by omega)

theorem unchanged (ha : a<r.count) (hk : k<r.count)
    (miss : ∀ j, j<k → v≠r.loc a j) : r.descent a k v=⟨v,0⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [descent,compose,line_adj (r.loc_edge ha hk),if_neg (miss _ (by omega))]
    simp [ih (by omega) (fun j hj => miss j (by omega))]

theorem changed (ha : a<r.count) (hk : k<r.count) (hi : i<k) :
    r.descent a k (r.loc a i)=⟨r.loc a (i+1),1⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [descent,compose,line_adj (r.loc_edge ha hk)]
    by_cases eq : i=k
    · subst i
      rw [if_pos rfl]
      have rest := r.unchanged (v:=r.loc a (k+1)) ha (by omega : k<r.count)
        (fun j hj e => by have := r.roll_unique ha hk (by omega) e;omega)
      simp [rest]
    have diff : r.loc a i≠r.loc a k :=
      fun e => eq (r.roll_unique ha (by omega) (by omega) e)
    rw [if_neg diff]
    simp [ih (by omega) (by omega)]

#print axioms hit
#print axioms descended
#print axioms changed

def cut (c : XY) : Flow := fun v => if v=c then ⟨v,0⟩ else r.spin v

theorem cut_eq (ha : a<r.count) :
    r.descent a (r.count-1) = r.cut (r.point a) := by
  have last : r.count-1<r.count := by omega
  funext v
  by_cases mem : r.Image v
  · obtain ⟨j,hj,rfl⟩ := mem
    by_cases eq : a=j
    · subst j
      rw [cut,if_pos rfl]
      apply r.unchanged ha last
      intro k hk same
      have bad := r.roll_unique ha last (by omega : k<r.count)
        (by rw [loc,r.roll_end ha];exact same)
      omega
    obtain ⟨i,hi,idx⟩ := r.roll_hits ha hj eq
    have ne : r.point j≠r.point a := fun e => eq (r.simple _ _ ha hj e.symm)
    rw [cut,if_neg ne,r.hit hj]
    have got := r.changed ha last hi
    rwa [loc,loc,r.roll_next ha (by omega),idx] at got
  have off : v≠r.point a := fun e => mem ⟨_,ha,e.symm⟩
  rw [cut,if_neg off,r.free mem]
  exact r.unchanged ha last (fun j hj e => mem ⟨_,r.roll_in ha (by omega : j<r.count),e.symm⟩)

theorem sound_cut (ha : a<r.count) :
    Sound n (r.point a) (r.point (r.next a)) (r.cut (r.point a)) := by
  have step : Sound n (r.loc a (r.count-1)) (r.loc a 0) (r.descent a (r.count-1)) :=
    @descended n r a (r.count-1) ha (by omega)
  rwa [r.cut_eq ha,loc,loc,r.roll_end ha,r.roll_start ha] at step

theorem next_unique (hi : i<r.count) (hj : j<r.count) (eq : r.next i=r.next j) : i=j := by
  unfold next at eq
  split at eq <;> split at eq <;> first | contradiction | omega

theorem missing (ha : a<r.count) (ne : v≠r.point a) :
    (r.spin v).pos≠r.point (r.next a) := by
  by_cases mem : r.Image v
  · obtain ⟨j,hj,rfl⟩ := mem
    rw [r.hit hj]
    intro e
    exact ne (congrArg r.point (r.next_unique hj ha
      (r.simple _ _ (r.next_in j) (r.next_in a) e)))
  rw [r.free mem]
  exact fun eq => mem ⟨_,r.next_in a,eq.symm⟩

theorem move (v : XY) : r.spin v=⟨v,0⟩ ∨
    r.Image v ∧ r.Image (r.spin v).pos ∧ Adj (r.spin v).pos v ∧ (r.spin v).cost=1 := by
  rcases r.cases_on v with zero|⟨i,hi,rfl,hit⟩
  · exact .inl zero
  rw [hit]
  exact .inr ⟨⟨_,hi,rfl⟩,⟨_,r.next_in i,rfl⟩,r.link _ hi,rfl⟩

#print axioms sound_cut
#print axioms missing
#print axioms move

-- MARKER
end Ring
end Geo.Payer
