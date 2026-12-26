-- SPDX-License-Identifier: MIT
-- 额外两步落在同一牌、同一轴。直接把真实走法转成逐牌逐轴计数。
import GeoForced
import LinearConflict
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Axis
variable {A : Type} [DecidableEq A] {n : Nat}
  {u z t : Normal n} {l : Number n}
  {w v : List (Full (Number n))}

-- 计数的逐项弱不等式加总长度恰相等，推出所有项均相等。
def others (x y : A) : Nat := if x=y then 0 else 1

theorem except_cost (x : A) (w : List A) : cost (others x) w + count x w=w.length := by
  induction w with
  | nil => rfl
  | cons y w ih =>
    rw [cost_cons,count,List.length_cons]
    unfold others at *
    split <;> omega

theorem saturated {v w : List A} (len : v.length=w.length)
    (lower : ∀ x,count x v≤count x w) (x : A) : count x w=count x v := by
  have a := cost_counts (others x) _ _ lower
  have b := except_cost x v
  have c := except_cost x w
  have d := lower x
  omega

def wallet (n : Nat) (u t : Normal n) := cash (mdV u t) (mdH u t) (labels n)

theorem wallet_size (n : Nat) (u t : Normal n) :
    (wallet n u t).length=manhattan (labels n) t u := by
  have eq (i : Number n) : weight t u i=mdV u t i+mdH u t i := by
    simp only [weight,md,mdV,mdH,budgetH]
    omega
  rw [wallet,length_cash,←total_add,manhattan,← funext eq]

theorem wallet_entry (n : Nat) (u t : Normal n) (i : Number n) (b : Bool) :
    count (i,b) (wallet n u t)=axis b u t i := by
  let j : Sub [i] := ⟨i,by simp⟩
  have h := forget_tracked j b (wallet n u t)
  rw [← h]
  unfold wallet watched
  rw [tracked_cash _ (clean_labels n) _ _ [i] _ _ j.property,if_pos (complete_labels _ _)]
  cases b <;> rfl

theorem wallet_lower (common : Common project (rule n) u t w) (i : Number n) (b : Bool) :
    count (i,b) (wallet n u t)≤count (i,b) w := by
  rw [wallet_entry]
  exact cover_manhattan (common_covers common 1) (by decide) b i

theorem combine (a : Common project (rule n) u z v) (b : Common project (rule n) z t w) :
    Common project (rule n) u t (v++w) := by
  intro P
  rw [List.map_append]
  exact (a P).join (b P)

theorem displaced (home : u.1 l=t.1 l) (off : z.1 l≠t.1 l)
    (a : Common project (rule n) u z v) (b : Common project (rule n) z t w) :
    ∃ d,2≤count (l,d) (v++w) := by
  have ne : (z.1 l).1≠(t.1 l).1 ∨ (z.1 l).2≠(t.1 l).2 := by
    by_cases eq : (z.1 l).1=(t.1 l).1
    · exact Or.inr (fun bad => off (Prod.ext eq bad))
    exact Or.inl eq
  rcases ne with diff|diff
  · have left := wallet_lower a l true
    have right := wallet_lower b l true
    refine ⟨true,?_⟩
    rw [count_add]
    simp [wallet_entry,axis,mdV,home] at left right
    omega
  have left := wallet_lower a l false
  have right := wallet_lower b l false
  refine ⟨false,?_⟩
  rw [count_add]
  simp [wallet_entry,axis,mdH,budgetH,home] at left right
  omega

theorem one_axis (home : u.1 l=t.1 l) (d : Bool) (extra : 2≤count (l,d) w)
    (common : Common project (rule n) u t w) (len : w.length=manhattan (labels n) t u+2) :
    ∀ a,count a w=count a ((l,d)::(l,d)::wallet n u t) := by
  apply saturated
  · simp [wallet_size,len]
  rintro ⟨i,b⟩
  rw [count,count]
  by_cases eq : (i,b)=(l,d)
  · rw [eq,if_pos rfl,wallet_entry]
    have same : axis d u t l=0 := by cases d <;> simp [axis,mdV,mdH,budgetH,home]
    rw [same]
    exact extra
  rw [if_neg eq,Nat.zero_add,Nat.zero_add]
  exact wallet_lower common _ _

theorem trace (slip : Slip n u l) : ∃ (w : List (Full (Number n))) (d : Bool),
    w.length=score n u+2 ∧ Common project (rule n) u (rowGoal n) w ∧
    ∀ a,count a w=count a ((l,d)::(l,d)::wallet n u (rowGoal n)) := by
  obtain ⟨home,z,a,b,p,q,off,eq⟩ := slip
  obtain ⟨v,lv,s⟩ := path_wallet (simulate n) p
  obtain ⟨w,lw,t⟩ := path_wallet (simulate n) q
  obtain ⟨d,extra⟩ := displaced home off s t
  have len : (v++w).length=score n u+2 := by rw [List.length_append,lv,lw,eq]
  exact ⟨_,d,len,combine s t,one_axis home d extra (combine s t) len⟩

theorem exact_axes (slip : Slip n u l) (P : List (Number n)) (miss : l∉P) :
    ∃ w, Charged (rule n P) (project P u) w (project P (rowGoal n)) ∧
      ∀ i∈P, ∀ b,count (some i,b) w=axis b u (rowGoal n) i := by
  obtain ⟨w,d,_,run,pay⟩ := trace slip
  refine ⟨_,run P,?_⟩
  intro i hit b
  have ne : i≠l := fun eq => miss (eq ▸ hit)
  change count (watched ⟨i,hit⟩ b) _=_
  rw [forget_tracked,pay,count,count]
  simp [wallet_entry,ne]

-- 两个词的所有全标签计数一样时，遗忘后的所有收费也一样。
theorem cost_eq {v w : List A} (eq : ∀ a,count a v=count a w) (f : A → Nat) :
    cost f v=cost f w :=
  Nat.le_antisymm (cost_counts f _ _ (fun a => Nat.le_of_eq (eq a)))
    (cost_counts f _ _ (fun a => Nat.le_of_eq (eq a).symm))

theorem forgotten {B : Type} [DecidableEq B] {v w : List A}
    (eq : ∀ a,count a v=count a w) (f : A → B) (b : B) :
    count b (v.map f)=count b (w.map f) := by
  let g := fun a => if b=f a then 1 else 0
  have paid (r : List A) : count b (r.map f)=cost g r := by
    induction r with
    | nil => rfl
    | cons a r ih => rw [List.map_cons,count,ih,cost_cons]
  rw [paid,paid,cost_eq eq]

#print axioms wallet_size
#print axioms wallet_entry
#print axioms one_axis
#print axioms trace
#print axioms exact_axes
#print axioms forgotten

-- MARKER
end Geo.Axis
