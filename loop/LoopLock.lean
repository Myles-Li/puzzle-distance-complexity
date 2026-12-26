-- SPDX-License-Identifier: MIT
-- 普通 Loopover 的轨迹锁定。只使用 Lean 4.8.0 自带的 Init。
import Init
namespace LoopLock

abbrev Cell := Int × Int
inductive Step where
  | H : Int → Bool → Step
  | V : Int → Bool → Step

open Step
abbrev Word := List Step
def unit (d : Bool) : Int := if d then 1 else -1

-- 用整坐标记录轨迹，比较终点时才按边长成对取余。
def same (n : Int) (p q : Cell) : Prop :=
  p.1 % n = q.1 % n ∧ p.2 % n = q.2 % n

def act (n : Int) (s : Step) (p : Cell) : Cell :=
  match s with
  | H r d => (p.1, if p.1 % n = r % n then p.2 + unit d else p.2)
  | V c d => (if p.2 % n = c % n then p.1 + unit d else p.1, p.2)

def run (n : Int) (p : Cell) : Word → Cell
  | [] => p
  | s :: w => run n (act n s p) w

theorem run_append (n : Int) (p : Cell) (a b : Word) :
    run n p (a++b) = run n (run n p a) b := by
  induction a generalizing p with
  | nil => rfl
  | cons s _ ih => exact ih (act n s p)

theorem add_congr {a b n : Int} (h : a%n = b%n) (d : Int) :
    (a+d)%n = (b+d)%n := by
  rw [Int.add_emod, Int.add_emod b, h]

theorem add_cancel {a b n d : Int} (h : (a+d)%n = (b+d)%n) :
    a%n = b%n := by
  have e := add_congr h (-d)
  rw [show a+d + -d = a by omega, show b+d + -d = b by omega] at e
  exact e

theorem act_rev {n : Int} {s : Step} {p q : Cell}
    (h : same n (act n s p) (act n s q)) : same n p q := by
  cases s with
  | H r d =>
    simp only [act, same] at h
    obtain ⟨a,b⟩ := h
    rw [a] at b
    split at b
    · exact ⟨a, add_cancel b⟩
    · exact ⟨a,b⟩
  | V c d =>
    simp only [act, same] at h
    obtain ⟨a,b⟩ := h
    rw [b] at a
    split at a
    · exact ⟨add_cancel a,b⟩
    · exact ⟨a,b⟩

-- 任意后缀都是双射，此处只需单射方向。
theorem run_rev {n : Int} {p q : Cell} {w : Word}
    (h : same n (run n p w) (run n q w)) : same n p q := by
  induction w generalizing p q with
  | nil => exact h
  | cons s w ih =>
    simp only [run] at h
    exact act_rev (ih h)

theorem mod_small {a b n : Int} (h : a%n = b%n)
    (l : -n < a-b) (u : a-b < n) : a = b := by
  by_cases ha : a ≥ b
  · have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h
    rw [Int.emod_eq_of_lt (by omega) u] at e
    omega
  · have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h.symm
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
    omega

def dy (n c : Int) : Step → Int
  | H _ _ => 0
  | V j d => if c%n = j%n then unit d else 0

def vy (n c : Int) : Word → Int
  | [] => 0
  | s::w => dy n c s + vy n c w

def hit (n c : Int) : Step → Int
  | H _ _ => 0
  | V j _ => if c%n = j%n then 1 else 0

def cost (n c : Int) : Word → Int
  | [] => 0
  | s::w => hit n c s + cost n c w

theorem vy_append (n c : Int) (a b : Word) :
    vy n c (a++b) = vy n c a + vy n c b := by
  induction a with
  | nil => simp [vy]
  | cons s a ih =>
    change dy n c s + vy n c (a++b) = (dy n c s + vy n c a) + vy n c b
    rw [ih, Int.add_assoc]

theorem cost_append (n c : Int) (a b : Word) :
    cost n c (a++b) = cost n c a + cost n c b := by
  induction a with
  | nil => simp [cost]
  | cons s a ih =>
    change hit n c s + cost n c (a++b) = (hit n c s + cost n c a) + cost n c b
    rw [ih, Int.add_assoc]

theorem dy_bound (n c : Int) (s : Step) :
    -(hit n c s) ≤ dy n c s ∧ dy n c s ≤ hit n c s := by
  cases s with
  | H r d => simp [hit, dy]
  | V j d =>
    cases d <;> by_cases e : c%n = j%n <;> simp [hit, dy, unit, e]

theorem vy_bound (n c : Int) (w : Word) :
    -(cost n c w) ≤ vy n c w ∧ vy n c w ≤ cost n c w := by
  induction w with
  | nil => simp [cost, vy]
  | cons s w ih =>
    have hs := dy_bound n c s
    simp only [cost, vy]
    omega

-- 列净位移为零时，任意连续段的振幅不超过本列步数的一半。
theorem interval {n c t : Int} {a b e : Word}
    (hz : vy n c (a++b++e) = 0) (hk : cost n c (a++b++e) ≤ 2*t+1) :
    -t ≤ vy n c b ∧ vy n c b ≤ t := by
  have ha := vy_bound n c a
  have hb := vy_bound n c b
  have he := vy_bound n c e
  rw [vy_append, vy_append] at hz
  rw [cost_append, cost_append] at hk
  omega

-- 半径 t 内没有横步。
def quiet (n r t : Int) (w : Word) : Prop :=
  ∀ i d, H i d ∈ w → ∀ e : Int, -t ≤ e → e ≤ t → (r+e)%n ≠ i%n

theorem vertical_only {n r t c p : Int} {w : Word}
    (hq : quiet n r t w)
    (hp : ∀ a b : Word, w = a++b →
      -t ≤ p + vy n c a - r ∧ p + vy n c a - r ≤ t) :
    run n (p,c) w = (p+vy n c w,c) := by
  induction w generalizing p with
  | nil => simp [run, vy]
  | cons s w ih =>
    have tail : quiet n r t w := by
      intro i d h
      exact hq i d (List.mem_cons.mpr (Or.inr h))
    have hin : act n s (p,c) = (p + dy n c s,c) := by
      cases s with
      | H i d =>
        have e := hp [] (H i d :: w) rfl
        simp only [vy] at e
        have hne := hq i d (List.mem_cons.mpr (Or.inl rfl)) (p-r) (by omega) (by omega)
        rw [show r+(p-r)=p by omega] at hne
        simp [act,dy,hne]
      | V j d =>
        by_cases e : c%n=j%n <;> simp [act,dy,e]
    have tailp : ∀ a b : Word, w = a++b →
        -t ≤ p+dy n c s+vy n c a-r ∧ p+dy n c s+vy n c a-r ≤ t := by
      intro a b h
      have e := hp (s::a) b (by rw [h]; rfl)
      simp only [vy] at e
      omega
    rw [run,hin,ih tail tailp,vy,Int.add_assoc]



-- 若某行仅出手一次，附近无别的横步，那么这一刻的列位移
-- 必须与目标指定位一致。局部目标假设只涉及本行附近哪些初始块固定。
theorem lock_one {n r t c x : Int} {a b : Word} {d : Bool}
    (hn : 2 ≤ n)
    (ha : quiet n r t a) (hb : quiet n r t b)
    (hz : vy n c (a++H r d :: b) = 0)
    (hk : cost n c (a++H r d :: b) ≤ 2*t+1)
    (fixed : ∀ e : Int, -t ≤ e → e ≤ t → e ≠ x →
      same n (run n (r-e,c) (a++H r d :: b)) (r-e,c)) :
    vy n c a = x := by
  have hwhole : -t ≤ vy n c a ∧ vy n c a ≤ t :=
    interval (a:=[]) (b:=a) (e:=H r d :: b) hz hk
  have pre : run n (r-vy n c a,c) a = (r,c) := by
    have h : run n (r-vy n c a,c) a =
        (r-vy n c a+vy n c a,c) := by
      apply vertical_only ha
      intro l u hu
      have z : vy n c (l++u++H r d :: b) = 0 := by rw [←hu]; exact hz
      have k : cost n c (l++u++H r d :: b) ≤ 2*t+1 := by rw [←hu]; exact hk
      have e := interval z k
      rw [hu,vy_append]
      omega
    rw [h,show r-vy n c a+vy n c a=r by omega]
  have post : run n (r,c) b = (r-vy n c a,c) := by
    have h : run n (r,c) b = (r+vy n c b,c) := by
      apply vertical_only hb
      intro l u hu
      have e : a++[H r d]++l++u = a++H r d :: b := by
        rw [List.append_assoc,List.append_assoc,←hu]
        rfl
      have z : vy n c (a++[H r d]++l++u) = 0 := by rw [e]; exact hz
      have k : cost n c (a++[H r d]++l++u) ≤ 2*t+1 := by rw [e]; exact hk
      have q := interval z k
      omega
    rw [vy_append,vy] at hz
    change vy n c a+(0+vy n c b)=0 at hz
    rw [h,show r+vy n c b=r-vy n c a by omega]
  by_cases h : vy n c a = x
  · exact h
  · have bad := fixed _ hwhole.1 hwhole.2 h
    rw [run_append,pre,run] at bad
    have coll : same n (run n (act n (H r d) (r,c)) b) (run n (r,c) b) := by
      rw [post]
      exact bad
    have back := (run_rev coll).2
    simp only [act, if_pos rfl] at back
    have u : unit d = 1 ∨ unit d = -1 := by cases d <;> simp [unit]
    have contra := mod_small back (by omega) (by omega)
    change c+unit d=c at contra
    omega

-- 所有低成本列由同一横步同时读取，列的筛选可依赖候选词。
theorem lock_vector {n r t : Int} {a b : Word} {d : Bool} {x : Int → Int}
    (hn : 2 ≤ n) (ha : quiet n r t a) (hb : quiet n r t b)
    (hz : ∀ c, vy n c (a++H r d :: b) = 0)
    (fixed : ∀ c e : Int, -t ≤ e → e ≤ t → e ≠ x c →
      same n (run n (r-e,c) (a++H r d :: b)) (r-e,c)) :
    ∀ c : Int, cost n c (a++H r d :: b) ≤ 2*t+1 → vy n c a = x c := by
  intro c hk
  exact lock_one hn ha hb (hz c) hk (fixed c)

#print axioms lock_vector
end LoopLock

namespace LoopLock
open Step
-- 从禁用起点列表挑一个其余类未被用过的初始行号。
def avoid (n p : Int) (xs : List Int) : Prop :=
  ∀ i, i ∈ xs → p%n ≠ i%n

theorem avoid_cons {n p r : Int} {xs : List Int} :
    avoid n p (r::xs) ↔ p%n ≠ r%n ∧ avoid n p xs := by
  constructor
  · intro h
    exact ⟨h r (List.mem_cons.mpr (Or.inl rfl)),
      fun i hi => h i (List.mem_cons.mpr (Or.inr hi))⟩
  · rintro ⟨hr,hx⟩ i hi
    cases List.mem_cons.mp hi with
    | inl e => rw [e]; exact hr
    | inr h => exact hx i h

theorem avoid_append {n p : Int} {xs ys : List Int} :
    avoid n p (xs++ys) ↔ avoid n p xs ∧ avoid n p ys := by
  induction xs with
  | nil => simp [avoid]
  | cons r xs ih =>
    change avoid n p (r::(xs++ys)) ↔ _
    rw [avoid_cons,ih,avoid_cons,and_assoc]

def remove (n p : Int) : List Int → List Int
  | [] => []
  | i::xs => if p%n = i%n then remove n p xs else i::remove n p xs

theorem remove_le (n p : Int) (xs : List Int) :
    (remove n p xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [remove]
  | cons i xs ih =>
    rw [remove]
    split <;> simp only [List.length_cons] <;> omega

theorem remove_lt {n p : Int} {xs : List Int} (h : ¬avoid n p xs) :
    (remove n p xs).length < xs.length := by
  induction xs with
  | nil => simp [avoid] at h
  | cons i xs ih =>
    rw [remove]
    split
    · have u := remove_le n p xs
      simp only [List.length_cons]
      omega
    · rename_i hne
      have e := ih (fun he => h (avoid_cons.mpr ⟨hne,he⟩))
      simp only [List.length_cons]
      omega

theorem avoid_remove {n p q : Int} {xs : List Int}
    (hne : q%n ≠ p%n) (h : avoid n q (remove n p xs)) :
    avoid n q xs := by
  induction xs with
  | nil => simp [avoid]
  | cons i xs ih =>
    rw [remove] at h
    split at h
    · rename_i heq
      exact avoid_cons.mpr ⟨by rw [←heq]; exact hne, ih h⟩
    · exact avoid_cons.mpr ⟨(avoid_cons.mp h).1, ih (avoid_cons.mp h).2⟩

theorem fresh_aux {m : Nat} {n lo : Int} {xs : List Int}
    (hl : xs.length ≤ m) (hn : (m : Int) < n) :
    ∃ p : Int, lo ≤ p ∧ p ≤ lo + m ∧ avoid n p xs := by
  induction m generalizing lo xs with
  | zero =>
    cases xs with
    | nil => exact ⟨lo,by omega,by omega,by simp [avoid]⟩
    | cons i xs => simp at hl
  | succ m ih =>
    by_cases h : avoid n lo xs
    · exact ⟨lo,by omega,by omega,h⟩
    have ht := remove_lt h
    obtain ⟨p,hp,hu,ha⟩ := ih (lo:=lo+1) (xs:=remove n lo xs) (by omega) (by omega)
    have hne : p%n ≠ lo%n := by
      intro e
      have z := mod_small e (by omega) (by omega)
      omega
    exact ⟨p,by omega,by omega,avoid_remove hne ha⟩

theorem fresh {n : Int} {xs : List Int} (hn : (xs.length : Int) < n) :
    ∃ p : Int, 0 ≤ p ∧ p < n ∧ avoid n p xs := by
  obtain ⟨p,hp,hu,ha⟩ := fresh_aux (lo:=0) (xs:=xs) (Nat.le_refl _) hn
  exact ⟨p,hp,by omega,ha⟩

-- 每个横步至多拦截一个尚未离开原列的初始块。
def blockers (n c y : Int) : Word → List Int
  | [] => []
  | H r _::w => (r-y)::blockers n c y w
  | V j d::w => blockers n c (y+dy n c (V j d)) w

theorem blockers_le (n c y : Int) (w : Word) :
    (blockers n c y w).length ≤ w.length := by
  induction w generalizing y with
  | nil => simp [blockers]
  | cons s w ih =>
    cases s with
    | H r d =>
      have e := ih y
      simp only [blockers,List.length_cons]
      omega
    | V j d =>
      have e := ih (y+dy n c (V j d))
      simp only [blockers,List.length_cons]
      omega

theorem unblocked {n c p y : Int} {w : Word}
    (h : avoid n p (blockers n c y w)) :
    run n (p+y,c) w = (p+y+vy n c w,c) := by
  induction w generalizing y with
  | nil => simp [run,vy]
  | cons s w ih =>
    cases s with
    | H r d =>
      have e := avoid_cons.mp h
      have hne : (p+y)%n ≠ r%n := by
        intro hq
        have u := add_congr hq (-y)
        rw [show p+y + -y = p by omega, show r + -y = r-y by omega] at u
        exact e.1 u
      have z := ih e.2
      simp [run,act,hne,vy,dy,z]
    | V j d =>
      have he : act n (V j d) (p+y,c) = (p+(y+dy n c (V j d)),c) := by
        by_cases e : c%n=j%n <;> simp [act,dy,e,Int.add_assoc]
      have u := ih (y:=y+dy n c (V j d)) h
      rw [run,he,u,vy]
      simp [Int.add_assoc]

theorem cost_le (n c : Int) (w : Word) : cost n c w ≤ w.length := by
  induction w with
  | nil => simp [cost]
  | cons s w ih =>
    have he : hit n c s ≤ 1 := by
      cases s with
      | H r d => simp [hit]
      | V j d => by_cases e : c%n=j%n <;> simp [hit,e]
    rw [cost,List.length_cons]
    omega

-- 一列内，除去少量例外，所有块最终的竖位移均为 z。
-- 只要棋盘比词长与例外数之和稍宽，就能读出整值净位移。
theorem read_vertical {n c z : Int} {w : Word} {exc : List Int}
    (hn : (w.length : Int)+exc.length+z.natAbs < n)
    (normal : ∀ p : Int, 0 ≤ p → p<n → avoid n p exc →
      (run n (p,c) w).1%n = (p+z)%n) :
    vy n c w = z := by
  have hlen : ((blockers n c 0 w ++ exc).length : Int) < n := by
    have e := blockers_le n c 0 w
    rw [List.length_append]
    omega
  obtain ⟨p,hp,hu,ha⟩ := fresh hlen
  obtain ⟨hb,he⟩ := avoid_append.mp ha
  have e := normal p hp hu he
  have q := unblocked hb
  simp only [Int.add_zero] at q
  rw [q] at e
  change (p+vy n c w)%n=(p+z)%n at e
  have l := cost_le n c w
  have t := vy_bound n c w
  have res := mod_small e (by omega) (by omega)
  omega

def transpose : Step → Step
  | H r d => V r d
  | V c d => H c d

def flip (p : Cell) : Cell := (p.2,p.1)
def vx (n r : Int) (w : Word) := vy n r (w.map transpose)

theorem transpose_run (n : Int) (p : Cell) (w : Word) :
    run n (flip p) (w.map transpose) = flip (run n p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    have he : act n (transpose s) (flip p) = flip (act n s p) := by
      cases s <;> rfl
    rw [List.map_cons,run,he,ih,run]

theorem read_horizontal {n r z : Int} {w : Word} {exc : List Int}
    (hn : (w.length : Int)+exc.length+z.natAbs < n)
    (normal : ∀ p : Int, 0 ≤ p → p<n → avoid n p exc →
      (run n (r,p) w).2%n = (p+z)%n) :
    vx n r w = z := by
  apply read_vertical (exc:=exc)
  · rw [List.length_map]; exact hn
  intro p hp hu he
  change (run n (flip (r,p)) (w.map transpose)).1%n = _
  rw [transpose_run]
  exact normal p hp hu he

#print axioms read_vertical
#print axioms read_horizontal
end LoopLock

namespace LoopLock
open Step

-- 盘面规范：行列号标准化，目标行相距超过两倍半径，活动列少。
structure Layout (n t : Int) (rows cols : List Int) (x : Int → Int → Int) : Prop where
  positive : 1 ≤ t
  canonical : ∀ r, r ∈ rows → 0 ≤ r ∧ r < n
  bits : ∀ r, r ∈ rows → ∀ c, x r c = 0 ∨ x r c = 1
  support : ∀ r, r ∈ rows → ∀ c, avoid n c cols → x r c = 0
  sep : ∀ r s, r ∈ rows → s ∈ rows → r ≠ s → ∀ e : Int,
    -(2*t) ≤ e → e ≤ 2*t → (r+e)%n ≠ s%n

-- 给定词从恒等盘走到沿各条 (r-x(r,c),c) 依次右移的指定圈。
structure Realizes (n : Int) (rows : List Int) (x : Int → Int → Int) (w : Word) : Prop where
  ring : ∀ r, r ∈ rows → ∀ c, same n (run n (r-x r c,c) w) (r-x r (c+1),c+1)
  fixed : ∀ p c, (∀ r, r ∈ rows → p%n ≠ (r-x r c)%n) →
    same n (run n (p,c) w) (p,c)

theorem canonical_eq {n a b : Int} (ha : 0 ≤ a ∧ a < n) (hb : 0 ≤ b ∧ b < n)
    (e : a%n = b%n) : a = b := by
  rw [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at e
  exact e

-- 每列只有目标圈那几个起点可能改变行号。
theorem net_cols {n : Int} {rows : List Int} {x : Int → Int → Int} {w : Word}
    (hlen : (w.length : Int)+rows.length < n) (done : Realizes n rows x w) :
    ∀ c, vy n c w = 0 := by
  intro c
  apply read_vertical (exc:=rows.map (fun r => r-x r c))
  · rw [List.length_map]
    simp [hlen]
  intro p _ _ h
  have e := done.fixed p c (fun r hr => h _ (List.mem_map_of_mem (fun a => a-x a c) hr))
  simpa using e.1

theorem net_rows {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (hlen : (w.length : Int)+cols.length+1 < n)
    (lay : Layout n t rows cols x) (done : Realizes n rows x w) :
    ∀ r, 0 ≤ r → r < n → vx n r w = if r ∈ rows then 1 else 0 := by
  intro r hr hu
  by_cases hm : r ∈ rows
  · rw [if_pos hm]
    apply read_horizontal (exc:=cols)
    · simpa using hlen
    intro c _ _ hc
    have e := (done.ring r hm c).2
    rw [lay.support r hm c hc, Int.sub_zero] at e
    exact e
  · rw [if_neg hm]
    apply read_horizontal (exc:=cols)
    · simp; omega
    intro c _ _ hc
    have hf : ∀ s, s ∈ rows → r%n ≠ (s-x s c)%n := by
      intro s hs e
      rw [lay.support s hs c hc, Int.sub_zero] at e
      have z := canonical_eq ⟨hr,hu⟩ (lay.canonical s hs) e
      exact hm (z.symm ▸ hs)
    simpa using (done.fixed r c hf).2

theorem near_fixed {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (hn : 2*t < n) (lay : Layout n t rows cols x) (done : Realizes n rows x w)
    {r : Int} (hr : r ∈ rows) :
    ∀ c e : Int, -t ≤ e → e ≤ t → e ≠ x r c →
      same n (run n (r-e,c) w) (r-e,c) := by
  intro c e hl hu hne
  apply done.fixed
  intro s hs he
  have ht := lay.positive
  have hbit := lay.bits s hs c
  by_cases h : r = s
  · subst s
    have eq := mod_small he (by omega) (by omega)
    omega
  · have y := add_congr he (x s c)
    rw [show r-e+x s c = r+(x s c-e) by omega, show s-x s c+x s c = s by omega] at y
    exact lay.sep r s hr hs h _ (by omega) (by omega) y

-- 每个原始横步按行号和正负方向计数。
def occ (r : Int) (d : Bool) : Word → Int
  | [] => 0
  | H i b :: w => (if i = r ∧ b = d then 1 else 0) + occ r d w
  | V _ _ :: w => occ r d w

theorem occ_nonneg (r : Int) (d : Bool) (w : Word) : 0 ≤ occ r d w := by
  induction w with
  | nil => simp [occ]
  | cons s w ih =>
    cases s with
    | V j b => exact ih
    | H i b => rw [occ]; split <;> omega

theorem occ_positive {r : Int} {d : Bool} {w : Word} :
    0 < occ r d w ↔ H r d ∈ w := by
  induction w with
  | nil => simp [occ]
  | cons s w ih =>
    cases s with
    | V j b => simp [occ,ih]
    | H i b =>
      rw [occ]
      have h := occ_nonneg r d w
      by_cases hr : i = r
      · subst i
        by_cases hd : b = d
        · subst b
          simp
          omega
        · simp [hd,Ne.symm hd,ih]
      · simp [hr,Ne.symm hr,ih]

theorem occ_append (r : Int) (d : Bool) (a b : Word) :
    occ r d (a++b) = occ r d a + occ r d b := by
  induction a with
  | nil => simp [occ]
  | cons s a ih =>
    cases s with
    | V j e => exact ih
    | H i e =>
      change (if i = r ∧ e = d then 1 else 0) + occ r d (a++b) =
        ((if i = r ∧ e = d then 1 else 0) + occ r d a) + occ r d b
      rw [ih,Int.add_assoc]

def validRows (n : Int) (w : Word) : Prop :=
  ∀ i b, H i b ∈ w → 0 ≤ i ∧ i<n

theorem vx_occ {n r : Int} {w : Word}
    (hr : 0 ≤ r ∧ r<n) (hw : validRows n w) :
    vx n r w = occ r true w - occ r false w := by
  induction w with
  | nil => simp [vx,vy,occ]
  | cons s w ih =>
    have he := ih (fun i d hi => hw i d (List.mem_cons.mpr (Or.inr hi)))
    cases s with
    | V j b =>
      simp [vx,transpose,vy,dy,occ] at he ⊢
      exact he
    | H i b =>
      have hi := hw i b (List.mem_cons_self _ _)
      have iff : r%n = i%n ↔ i=r := by
        exact ⟨fun e => (canonical_eq hr hi e).symm, by intro e; rw [e]⟩
      unfold vx at he ⊢
      cases b <;> by_cases eq : i=r <;> simp [vy,transpose,dy,occ,iff,eq,unit] <;> omega

end LoopLock

namespace LoopLock
open Step

theorem split_step {w : Word} {s : Step} (h : s ∈ w) :
    ∃ a b : Word, w = a ++ s::b := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    cases List.mem_cons.mp h with
    | inl e => subst x; exact ⟨[],w,rfl⟩
    | inr hi =>
      obtain ⟨a,b,e⟩ := ih hi
      exact ⟨x::a,b,by rw [e]; rfl⟩

def clean (n r t : Int) (w : Word) : Prop :=
  ∀ i, H i false ∈ w → ∀ e : Int, -t ≤ e → e ≤ t → (r+e)%n ≠ i%n

theorem clear_side {n r t : Int} {rows cols : List Int} {x : Int → Int → Int}
    {a b : Word}
    (lay : Layout n t rows cols x)
    (hr : r ∈ rows)
    (valid : validRows n (a++H r true::b))
    (net : ∀ i, 0 ≤ i → i < n →
      vx n i (a++H r true::b) = if i ∈ rows then 1 else 0)
    (free : clean n r t (a++H r true::b)) :
    quiet n r t a ∧ quiet n r t b := by
  have hnone : ∀ i d, H i d ∈ a ∨ H i d ∈ b →
      ∀ e : Int, -t ≤ e → e ≤ t → (r+e)%n ≠ i%n := by
    intro i d hm e hl hu he
    have hpos : 0 < occ i d a ∨ 0 < occ i d b :=
      hm.imp occ_positive.mpr occ_positive.mpr
    have hzero : occ i false (a++H r true::b) = 0 := by
      have u := occ_nonneg i false (a++H r true::b)
      have v : ¬ 0 < occ i false (a++H r true::b) :=
        fun h => free i (occ_positive.mp h) e hl hu he
      omega
    have hfull : H i d ∈ a++H r true::b := by
      apply occ_positive.mp
      rw [occ_append,occ]
      have h1 := occ_nonneg i d a
      have h2 := occ_nonneg i d b
      split <;> omega
    have hi := valid i d hfull
    have neti := net i hi.1 hi.2
    rw [vx_occ hi valid,hzero] at neti
    cases d with
    | false => exact free i hfull e hl hu he
    | true =>
      by_cases h : r = i
      · subst i
        rw [if_pos hr,occ_append,occ,if_pos ⟨rfl,rfl⟩] at neti
        have u := occ_nonneg r true a
        have v := occ_nonneg r true b
        omega
      · have hm' : i ∉ rows := by
          intro hh
          have t0 := lay.positive
          exact lay.sep r i hr hh h _ (by omega) (by omega) he
        rw [if_neg hm'] at neti
        have hv := occ_positive.mpr hfull
        omega
  exact ⟨fun i d h => hnone i d (Or.inl h), fun i d h => hnone i d (Or.inr h)⟩

-- 主接口。只从目标、短词长度与无左移邻域，推出一个同时锁定的时刻。
theorem pin_row {n r t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (hn : 2*t < n)
    (hlenC : (w.length : Int)+rows.length < n)
    (hlenR : (w.length : Int)+cols.length+1 < n)
    (lay : Layout n t rows cols x)
    (done : Realizes n rows x w)
    (valid : validRows n w)
    (hr : r ∈ rows)
    (free : clean n r t w) :
    ∃ a b : Word, w = a ++ H r true::b ∧ quiet n r t a ∧ quiet n r t b ∧
      ∀ c : Int, cost n c w ≤ 2*t+1 → vy n c a = x r c := by
  have hnet := net_rows hlenR lay done
  have hrange := lay.canonical r hr
  have val := hnet r hrange.1 hrange.2
  rw [if_pos hr,vx_occ hrange valid] at val
  have nn := occ_nonneg r false w
  have pos : 0 < occ r true w := by omega
  obtain ⟨a,b,he⟩ := split_step (occ_positive.mp pos)
  subst w
  have ha := clear_side lay hr valid hnet free
  have ht := lay.positive
  exact ⟨a,b,rfl,ha.1,ha.2,lock_vector (by omega) ha.1 ha.2
    (net_cols hlenC done) (near_fixed hn lay done hr)⟩

#print axioms pin_row
end LoopLock

namespace LoopLock
open Step

-- 正向构造的形式化。y 是时间变化的列偏移，frame 把随动格还原成真实格。
def frame (y : Int → Int) (p : Cell) : Cell := (p.1 + y p.2,p.2)

inductive Plan (n : Int) (x : Int → Int → Int) :
    (Int → Int) → List Int → Word → Prop where
  | stop {y} : (∀ c, y c = 0) → Plan n x y [] []
  | horizontal {y r rows w} : r ∉ rows → (∀ c, y c = x r c) →
      Plan n x y rows w → Plan n x y (r::rows) (H r true::w)
  | vertical {y j d rows w} :
      Plan n x (fun c => y c + dy n c (V j d)) rows w →
      Plan n x y rows (V j d::w)

theorem vertical_frame (n j : Int) (d : Bool) (y : Int → Int) (p : Cell) :
    act n (V j d) (frame y p) = frame (fun c => y c + dy n c (V j d)) p := by
  by_cases e : p.2%n = j%n <;> simp [act,frame,dy,e,Int.add_assoc]

theorem horizontal_fixed {n r p c : Int} {x : Int → Int → Int} {y : Int → Int}
    (hy : ∀ a, y a = x r a) (ne : p%n ≠ (r-x r c)%n) :
    act n (H r true) (frame y (p,c)) = frame y (p,c) := by
  have he : (p+y c)%n ≠ r%n := by
    intro h
    have e := add_congr h (-(y c))
    rw [show p+y c + -(y c)=p by omega,show r + -(y c)=r-y c by omega,hy c] at e
    exact ne e
  simp [act,frame,he]

theorem horizontal_slot {n r c : Int} {x : Int → Int → Int} {y : Int → Int}
    (hy : ∀ a, y a = x r a) :
    act n (H r true) (frame y (r-x r c,c)) = frame y (r-x r (c+1),c+1) := by
  simp [act,frame,hy,unit]

theorem plan_fixed {n p c : Int} {x : Int → Int → Int} {y : Int → Int}
    {rows : List Int} {w : Word}
    (h : Plan n x y rows w)
    (outside : ∀ r, r ∈ rows → p%n ≠ (r-x r c)%n) :
    run n (frame y (p,c)) w = (p,c) := by
  induction h with
  | stop hz => simp [run,frame,hz]
  | @horizontal y r rows w _ hy _ ih =>
    rw [run,horizontal_fixed hy (outside r (List.mem_cons_self _ _))]
    exact ih (fun i hi => outside i (List.mem_cons.mpr (Or.inr hi)))
  | vertical _ ih =>
    rw [run,vertical_frame]
    exact ih outside

def separate (n : Int) (rows : List Int) (x : Int → Int → Int) : Prop :=
  ∀ r s, r ∈ rows → s ∈ rows → r ≠ s → ∀ c, (r-x r c)%n ≠ (s-x s c)%n

theorem layout_separates {n t : Int} {rows cols : List Int} {x : Int → Int → Int}
    (lay : Layout n t rows cols x) : separate n rows x := by
  intro r s hr hs hne c he
  have hrb := lay.bits r hr c
  have hsb := lay.bits s hs c
  have ht := lay.positive
  have e := add_congr he (x s c)
  rw [show r-x r c+x s c = r+(x s c-x r c) by omega, show s-x s c+x s c=s by omega] at e
  exact lay.sep r s hr hs hne _ (by omega) (by omega) e

theorem plan_ring {n r c : Int} {x : Int → Int → Int} {y : Int → Int}
    {rows : List Int} {w : Word}
    (h : Plan n x y rows w) (dis : separate n rows x) (hr : r ∈ rows) :
    run n (frame y (r-x r c,c)) w = (r-x r (c+1),c+1) := by
  induction h with
  | stop _ => simp at hr
  | @horizontal y s rows w fresh hy tail ih =>
    rw [run]
    have hs := List.mem_cons_self s rows
    by_cases e : r = s
    · subst s
      rw [horizontal_slot hy]
      apply plan_fixed tail
      intro j hj
      have hne : r ≠ j := fun hh => fresh (hh.symm ▸ hj)
      exact dis r j hr (List.mem_cons.mpr (Or.inr hj)) hne (c+1)
    · rw [horizontal_fixed hy (dis r s hr hs e c)]
      have dis' : separate n rows x := by
        intro u v hu hv
        exact dis u v (List.mem_cons.mpr (Or.inr hu)) (List.mem_cons.mpr (Or.inr hv))
      exact ih dis' ((List.mem_cons.mp hr).resolve_left e)
  | vertical _ ih =>
    rw [run,vertical_frame]
    exact ih dis hr

theorem realize_plan {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (lay : Layout n t rows cols x) (h : Plan n x (fun _ => 0) rows w) :
    Realizes n rows x w := by
  constructor
  · intro r hr c
    have e := plan_ring (c:=c) h (layout_separates lay) hr
    simp only [frame, Int.add_zero] at e
    rw [e]
    exact ⟨rfl,rfl⟩
  · intro p c outside
    have e := plan_fixed h outside
    simp only [frame, Int.add_zero] at e
    rw [e]
    exact ⟨rfl,rfl⟩

#print axioms realize_plan
end LoopLock

namespace LoopLock
open Step

-- 精确计数。横步的两种方向分开计数，竖步计数不区分方向。
def hori : Word → Nat
  | [] => 0
  | H _ _ :: w => 1 + hori w
  | V _ _ :: w => hori w

def vert (w : Word) : Nat := hori (w.map transpose)

def leftRows : Word → List Int
  | [] => []
  | H i false :: w => i :: leftRows w
  | _ :: w => leftRows w

theorem count_moves (w : Word) : hori w + vert w = w.length := by
  unfold vert
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp only [List.map_cons,transpose,hori,List.length_cons] <;> omega

theorem blocker_count (n c y : Int) (w : Word) :
    (blockers n c y w).length = hori w := by
  induction w generalizing y with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp [blockers,hori,ih,Nat.add_comm]

def distinct : List Int → Prop
  | [] => True
  | r::rs => r ∉ rs ∧ distinct rs

theorem extract_mem {i : Int} {ys : List Int} (h : i ∈ ys) :
    ∃ a b : List Int, ys = a ++ i::b := by
  induction ys with
  | nil => simp at h
  | cons j ys ih =>
    cases List.mem_cons.mp h with
    | inl e => subst j; exact ⟨[],ys,rfl⟩
    | inr hi =>
      obtain ⟨a,b,e⟩ := ih hi
      exact ⟨j::a,b,by rw [e]; rfl⟩

theorem without_mem {i j : Int} {a b : List Int} (ne : j ≠ i)
    (h : j ∈ a++i::b) : j ∈ a++b := by
  induction a with
  | nil => exact (List.mem_cons.mp h).resolve_left ne
  | cons k a ih =>
    cases List.mem_cons.mp h with
    | inl e => exact List.mem_cons.mpr (Or.inl e)
    | inr hh => exact List.mem_cons.mpr (Or.inr (ih hh))

-- 每个需要付费的目标都能指向一次事件，而一次事件只能支付一个目标。
theorem packing {xs ys : List Int} {R : Int → Int → Prop}
    (diff : distinct xs)
    (assign : ∀ r, r ∈ xs → ∃ i, i ∈ ys ∧ R r i)
    (separateR : ∀ r s, r ∈ xs → s ∈ xs → ∀ i, R r i → R s i → r=s) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons r xs ih =>
    have hr := List.mem_cons_self r xs
    have hsub : ∀ s, s ∈ xs → s ∈ r::xs :=
      fun s hs => List.mem_cons.mpr (Or.inr hs)
    obtain ⟨i,hi,rel⟩ := assign r hr
    obtain ⟨a,b,he⟩ := extract_mem hi
    subst ys
    have charge : ∀ s, s ∈ xs → ∃ j, j ∈ a++b ∧ R s j := by
      intro s hs
      obtain ⟨j,hj,hrel⟩ := assign s (hsub s hs)
      have ne : j ≠ i := by
        intro e
        subst j
        have heq := separateR r s hr (hsub s hs) i rel hrel
        exact diff.1 (heq.symm ▸ hs)
      exact ⟨j,without_mem ne hj,hrel⟩
    have le := ih diff.2 charge (fun u v hu hv => separateR u v (hsub u hu) (hsub v hv))
    simp only [List.length_cons,List.length_append] at le ⊢
    omega

-- 每个目标圈在每一列都有一个必须横移的原始块。
theorem ring_blocked {n r c : Int} {rows : List Int} {x : Int → Int → Int} {w : Word}
    (hn : 2 ≤ n) (done : Realizes n rows x w) (hr : r ∈ rows) :
    ¬ avoid n (r-x r c) (blockers n c 0 w) := by
  intro ha
  have u := unblocked ha
  simp only [Int.add_zero] at u
  have he := (done.ring r hr c).2
  rw [u] at he
  change c%n=(c+1)%n at he
  have z := mod_small he (by omega) (by omega)
  omega

theorem many_horizontal {n t : Int} {rows cols : List Int}
    {x : Int → Int → Int} {w : Word}
    (hn : 2 ≤ n) (lay : Layout n t rows cols x) (diff : distinct rows)
    (done : Realizes n rows x w) : rows.length ≤ hori w := by
  rw [← blocker_count n 0 0 w]
  apply packing (R:=fun r i => (r-x r 0)%n = i%n) diff
  · intro r hr
    apply Classical.byContradiction
    intro h
    exact ring_blocked (c:=0) hn done hr (fun i hi he => h ⟨i,hi,he⟩)
  · intro r s hr hs i er es
    apply Classical.byContradiction
    intro hne
    exact layout_separates lay r s hr hs hne 0 (er.trans es.symm)

-- 长度小于 n 即可。每列必有块从未横移，该块不可能在目标圈里。
theorem tight_cols {n : Int} {rows : List Int} {x : Int → Int → Int} {w : Word}
    (hn : 2 ≤ n) (short : (w.length : Int) < n) (done : Realizes n rows x w) :
    ∀ c, vy n c w = 0 := by
  intro c
  have len : ((blockers n c 0 w).length : Int) < n := by
    have u := blockers_le n c 0 w
    omega
  obtain ⟨p,_,_,ha⟩ := fresh len
  have outside : ∀ r, r ∈ rows → p%n ≠ (r-x r c)%n := by
    intro r hr he
    apply ring_blocked (c:=c) hn done hr
    intro i hi
    rw [←he]
    exact ha i hi
  have rb := unblocked ha
  simp only [Int.add_zero] at rb
  have z := (done.fixed p c outside).1
  rw [rb] at z
  change (p+vy n c w)%n=p%n at z
  have e := cost_le n c w
  have u := vy_bound n c w
  have h := mod_small z (by omega) (by omega)
  omega
end LoopLock

namespace LoopLock
open Step

-- 读横位移时只计可能干扰本行的竖步，适用于较小的棋盘。
theorem tight_horizontal {n r z : Int} {w : Word} {exc : List Int}
    (hn : (w.length : Int)+z.natAbs < n)
    (few : (vert w : Int)+exc.length < n)
    (normal : ∀ p : Int, 0 ≤ p → p<n → avoid n p exc →
      (run n (r,p) w).2%n = (p+z)%n) :
    vx n r w = z := by
  let t := w.map transpose
  have len : ((blockers n r 0 t ++ exc).length : Int) < n := by
    rw [List.length_append,blocker_count]
    unfold vert at few
    dsimp [t]
    omega
  obtain ⟨p,hp,hu,ha⟩ := fresh len
  obtain ⟨hb,he⟩ := avoid_append.mp ha
  have e := normal p hp hu he
  have q := unblocked hb
  simp only [Int.add_zero] at q
  have tr : run n (flip (r,p)) t = flip (run n (r,p) w) := transpose_run n (r,p) w
  change run n (p,r) t = flip (run n (r,p) w) at tr
  rw [q] at tr
  have et := congrArg Prod.fst tr
  change p+vy n r t=(run n (r,p) w).2 at et
  rw [←et] at e
  have l := cost_le n r t
  have tlen : t.length = w.length := List.length_map _ _
  have u := vy_bound n r t
  have res := mod_small e (by omega) (by omega)
  change vy n r t=z
  omega

theorem tight_rows {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : Word}
    (short : (w.length : Int)+1 < n)
    (size : cols.length ≤ rows.length)
    (lay : Layout n t rows cols x) (diff : distinct rows)
    (done : Realizes n rows x w) :
    ∀ r, 0 ≤ r → r < n → vx n r w = if r ∈ rows then 1 else 0 := by
  have hc := many_horizontal (by omega) lay diff done
  have sums := count_moves w
  have few : (vert w : Int)+cols.length < n := by omega
  intro r hr hu
  by_cases hm : r ∈ rows
  · rw [if_pos hm]
    apply tight_horizontal (exc:=cols) (by simpa using short) few
    intro c _ _ hc
    have e := (done.ring r hm c).2
    rw [lay.support r hm c hc, Int.sub_zero] at e
    exact e
  · rw [if_neg hm]
    apply tight_horizontal (exc:=cols) (by simp; omega) few
    intro c _ _ hc
    have hf : ∀ s, s ∈ rows → r%n ≠ (s-x s c)%n := by
      intro s hs e
      rw [lay.support s hs c hc, Int.sub_zero] at e
      have z := canonical_eq ⟨hr,hu⟩ (lay.canonical s hs) e
      exact hm (z.symm ▸ hs)
    simpa using (done.fixed r c hf).2

-- 没有重复的任意一组坏行，数目不超过全部左移次数。
theorem mem_left {i : Int} {w : Word} : i ∈ leftRows w ↔ H i false ∈ w := by
  induction w with
  | nil => simp [leftRows]
  | cons s w ih =>
    cases s with
    | H j b => cases b <;> simp [leftRows,ih]
    | V j b => simp [leftRows,ih]

theorem dirty_le {n t : Int} {rows cols bad : List Int} {x : Int → Int → Int}
    {w : Word} (lay : Layout n t rows cols x) (diff : distinct bad)
    (sub : ∀ r, r ∈ bad → r ∈ rows)
    (dirty : ∀ r, r ∈ bad → ¬clean n r t w) :
    bad.length ≤ (leftRows w).length := by
  apply packing (R:=fun r i => ∃ e : Int, -t ≤ e ∧ e ≤ t ∧ (r+e)%n=i%n) diff
  · intro r hr
    apply Classical.byContradiction
    intro h
    exact dirty r hr (fun i hi e hl hu he => h ⟨i,mem_left.mpr hi,e,hl,hu,he⟩)
  · intro r s hr hs i hri hsi
    obtain ⟨e,el,eu,er⟩ := hri
    obtain ⟨f,fl,fu,fs⟩ := hsi
    have z := add_congr (er.trans fs.symm) (-f)
    rw [show r+e + -f = r+(e-f) by omega, show s+f + -f = s by omega] at z
    apply Classical.byContradiction
    intro hne
    exact lay.sep r s (sub r hr) (sub s hs) hne _ (by omega) (by omega) z

#print axioms tight_rows
#print axioms tight_cols
#print axioms dirty_le
end LoopLock

namespace LoopLock
open Step

-- 只需有限区间上的整数和，不依赖 Mathlib。
def total : Nat → (Int → Int) → Int
  | 0, _ => 0
  | k+1, f => f k + total k f

theorem total_ext {k : Nat} {f g : Int → Int}
    (eq : ∀ i, 0 ≤ i → i < (k : Int) → f i = g i) :
    total k f = total k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [total,total,eq k (by omega) (by omega), ih (by intro i hl hu; apply eq <;> omega)]

theorem total_add (k : Nat) (f g : Int → Int) :
    total k (fun i => f i + g i) = total k f + total k g := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total,ih]
    omega

theorem total_zero (k : Nat) : total k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [total,ih]

def indicator (i : Int) (a : Int) : Int := if a=i then 1 else 0

theorem total_indicator {k : Nat} {i : Int} (lo : 0 ≤ i) (hi : i < (k : Int)) :
    total k (indicator i) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [total]
    by_cases e : (k : Int) = i
    · have z : total k (indicator i) = 0 := by
        rw [←total_zero k]
        apply total_ext
        intro a _ hu
        simp [indicator, show a ≠ i by omega]
      simp [z,indicator,e]
    · rw [ih (by omega)]
      simp [indicator,e]

theorem total_rows {k : Nat} {rows : List Int}
    (diff : distinct rows)
    (can : ∀ r, r ∈ rows → 0 ≤ r ∧ r < (k : Int)) :
    total k (fun i => if i ∈ rows then 1 else 0) = (rows.length : Int) := by
  induction rows with
  | nil => simpa using total_zero k
  | cons r rows ih =>
    have sub : ∀ s, s ∈ rows → s ∈ r::rows := fun s hs => List.mem_cons.mpr (Or.inr hs)
    have he := ih diff.2 (fun s hs => can s (sub s hs))
    have hr := can r (List.mem_cons_self _ _)
    have add : total k (fun i => if i ∈ r::rows then 1 else 0) =
        total k (fun i => indicator r i + if i ∈ rows then 1 else 0) := by
      apply total_ext
      intro i _ _
      by_cases q : i=r
      · subst i; simp [indicator,diff.1]
      · simp [indicator,q]
    rw [add,total_add,total_indicator hr.1 hr.2,he,List.length_cons]
    omega

theorem total_hori {k : Nat} {w : Word}
    (valid : validRows k w) :
    total k (fun i => occ i true w - occ i false w) =
      (hori w : Int) - 2*(leftRows w).length := by
  induction w with
  | nil => simpa [hori,leftRows,occ] using total_zero k
  | cons s w ih =>
    have tail := ih (fun i b hi => valid i b (List.mem_cons.mpr (Or.inr hi)))
    cases s with
    | V j b => simpa [occ,hori,leftRows] using tail
    | H j b =>
      have hj := valid j b (List.mem_cons_self _ _)
      have delta := total_indicator hj.1 hj.2
      cases b with
      | true =>
        have add : total k (fun i => occ i true (H j true::w)-occ i false (H j true::w)) =
            total k (fun i => indicator j i + (occ i true w - occ i false w)) := by
          apply total_ext
          intro i _ _
          by_cases e : i=j <;> simp [occ,indicator,e,Ne.symm,Int.add_sub_assoc]
        rw [add,total_add,delta,tail,hori]
        simp only [leftRows]
        omega
      | false =>
        have add : total k (fun i => occ i true (H j false::w)-occ i false (H j false::w))
            + total k (indicator j) = total k (fun i => occ i true w - occ i false w) := by
          rw [←total_add]
          apply total_ext
          intro i _ _
          by_cases e : i=j
          · subst i; simp [occ,indicator]; omega
          · simp [occ,indicator,e,Ne.symm e]
        rw [delta,tail] at add
        rw [hori,leftRows,List.length_cons]
        omega

theorem budget {n : Int} {w : Word} {rows : List Int}
    (hn : 0 ≤ n) (diff : distinct rows)
    (can : ∀ r, r ∈ rows → 0 ≤ r ∧ r < n)
    (valid : validRows n w)
    (net : ∀ i, 0 ≤ i → i < n → vx n i w = if i ∈ rows then 1 else 0) :
    w.length = rows.length + 2*(leftRows w).length + vert w := by
  have e : (n.toNat : Int)=n := Int.toNat_of_nonneg hn
  have h₁ := total_hori (k:=n.toNat) (w:=w) (by rw [e]; exact valid)
  have h₂ := total_rows (k:=n.toNat) diff (by rw [e]; exact can)
  have h₃ : total n.toNat (fun i => occ i true w - occ i false w)
      = total n.toNat (fun i => if i ∈ rows then 1 else 0) := by
    apply total_ext
    intro i hi hu
    rw [e] at hu
    rw [←vx_occ ⟨hi,hu⟩ valid,net i hi hu]
  have h₄ := count_moves w
  omega

#print axioms budget
end LoopLock

namespace LoopLock
open Step

-- 时刻由前缀本身表示。scan 只读选中好行的向右步。
def scan (chosen : List Int) : Word → List Int
  | [] => []
  | H r true :: u => if r ∈ chosen then r::scan chosen u else scan chosen u
  | _ :: u => scan chosen u

theorem scan_mem {r : Int} {chosen : List Int} {w : Word} :
    r ∈ scan chosen w ↔ r ∈ chosen ∧ H r true ∈ w := by
  induction w with
  | nil => simp [scan]
  | cons s w ih =>
    cases s with
    | V j d => simp [scan,ih]
    | H i b =>
      cases b with
      | false => simp [scan,ih]
      | true =>
        by_cases eq : r=i
        · subst i; by_cases hr : r ∈ chosen <;> simp [scan,hr,ih]
        · by_cases hi : i ∈ chosen <;> simp [scan,hi,ih,eq]

theorem scan_distinct {chosen : List Int} {w : Word}
    (once : ∀ r, r ∈ chosen → occ r true w ≤ 1) :
    distinct (scan chosen w) := by
  induction w with
  | nil => simp [scan,distinct]
  | cons s w ih =>
    have tail := ih (by
      intro r hr
      have h := once r hr
      cases s with
      | V j d => exact h
      | H j d => rw [occ] at h; split at h <;> omega)
    cases s with
    | V j d => exact tail
    | H i b =>
      cases b with
      | false => exact tail
      | true =>
        by_cases hi : i ∈ chosen
        · rw [scan,if_pos hi,distinct]
          refine ⟨?_,tail⟩
          intro e
          have p := occ_positive.mpr (scan_mem.mp e).2
          have h := once i hi
          rw [occ, if_pos ⟨rfl,rfl⟩] at h
          omega
        · simp [scan,hi,tail]

-- 单坐标的闭游费用，从 a 启动，按列表访问，最后回零。
def norm (a : Int) : Int := if 0 ≤ a then a else -a

def trip (x : Int → Int) (a : Int) : List Int → Int
  | [] => norm a
  | r::rs => norm (a-x r) + trip x (x r) rs

def mass (x : Int → Int) : List Int → Int
  | [] => 0
  | r::rs => norm (x r) + mass x rs

theorem norm_tri (a b : Int) : norm a ≤ norm (a-b) + norm b := by
  unfold norm
  split <;> split <;> split <;> omega

theorem trip_move (x : Int → Int) (a b : Int) (rs : List Int) :
    trip x a rs ≤ norm (a-b)+trip x b rs := by
  cases rs with
  | nil => exact norm_tri a b
  | cons r rs =>
    have t := norm_tri (a-x r) (b-x r)
    rw [show a-x r-(b-x r)=a-b by omega] at t
    rw [trip,trip]
    omega

theorem trip_append (x : Int → Int) (a : Int) (rs extra : List Int) :
    trip x a (rs++extra) ≤ trip x a rs + 2*mass x extra := by
  induction rs generalizing a with
  | nil =>
    change trip x a extra ≤ norm a + 2*mass x extra
    induction extra generalizing a with
    | nil => simp [trip,mass]
    | cons r rs ih =>
      have e := ih (x r)
      have u : norm (a-x r) ≤ norm a + norm (x r) := by
        unfold norm
        split <;> split <;> split <;> omega
      rw [trip,mass]
      omega
  | cons r rs ih =>
    have z := ih (x r)
    change norm (a-x r) + trip x (x r) (rs++extra) ≤
      norm (a-x r)+trip x (x r) rs + 2*mass x extra
    omega

theorem trip_sparse {x : Int → Int} {rs : List Int}
    (few : mass x rs ≤ 2) : trip x 0 rs ≤ 4 := by
  have e := trip_append x 0 [] rs
  simp [trip,norm] at e
  omega

-- 只要求正在考察的单列上，每个所选事件发生时前缀与指定位一致。
def Reads (n c : Int) (x : Int → Int) (chosen : List Int) (y : Int) (w : Word) : Prop :=
  ∀ a r b, w = a++H r true::b → r ∈ chosen → y + vy n c a = x r

theorem trip_cheap {n c y : Int} {x : Int → Int} {chosen : List Int} {w : Word}
    (reads : Reads n c x chosen y w)
    (zero : y + vy n c w = 0) :
    trip x y (scan chosen w) ≤ cost n c w := by
  induction w generalizing y with
  | nil =>
    simp only [vy,Int.add_zero] at zero
    simp [zero,scan,trip,norm,cost]
  | cons s w ih =>
    have rd : Reads n c x chosen (y+dy n c s) w := by
      intro a r b he hr
      have e := reads (s::a) r b (by rw [he]; rfl) hr
      rw [vy] at e
      omega
    rw [vy] at zero
    have h := ih rd (by omega)
    rw [cost]
    cases s with
    | H i d =>
      simp only [dy,Int.add_zero] at h
      cases d with
      | false => simpa [scan,hit] using h
      | true =>
        by_cases hi : i ∈ chosen
        · have e := reads [] i w rfl hi
          simp only [vy,Int.add_zero] at e
          subst y
          simpa [scan,hi,trip,norm,hit] using h
        · simpa [scan,hi,hit] using h
    | V j b =>
      have e := trip_move x y (y+dy n c (V j b)) (scan chosen w)
      have d := dy_bound n c (V j b)
      have u : norm (y-(y+dy n c (V j b))) ≤ hit n c (V j b) := by
        unfold norm
        split <;> omega
      change trip x y (scan chosen w) ≤ hit n c (V j b)+cost n c w
      omega

#print axioms trip_cheap
end LoopLock

namespace LoopLock
open Step

theorem mass_join (x : Int → Int) (a b : List Int) :
    mass x (a++b) = mass x a + mass x b := by
  induction a with
  | nil => simp [mass]
  | cons r a ih => simp [mass,ih,Int.add_assoc]

theorem mass_nonneg (x : Int → Int) (rs : List Int) :
    0 ≤ mass x rs := by
  induction rs with
  | nil => simp [mass]
  | cons r rs ih =>
    rw [mass]
    have h : 0 ≤ norm (x r) := by unfold norm; split <;> omega
    omega

theorem mass_subset {rs sel : List Int} (x : Int → Int)
    (diff : distinct rs) (sub : ∀ r, r ∈ rs → r ∈ sel) :
    mass x rs ≤ mass x sel := by
  induction rs generalizing sel with
  | nil => exact mass_nonneg x sel
  | cons r rs ih =>
    obtain ⟨a,b,he⟩ := extract_mem (sub r (List.mem_cons_self _ _))
    subst sel
    have small : ∀ s, s ∈ rs → s ∈ a++b := by
      intro s hs
      apply without_mem (i:=r)
      · intro he
        exact diff.1 (he ▸ hs)
      · exact sub s (List.mem_cons.mpr (Or.inr hs))
    have e := ih diff.2 small
    rw [mass_join] at e
    rw [mass,mass_join,mass]
    omega

theorem total_le {k : Nat} {f g : Int → Int}
    (h : ∀ i, 0 ≤ i → i < (k : Int) → f i ≤ g i) :
    total k f ≤ total k g := by
  induction k with
  | zero => exact Int.le_refl _
  | succ k ih =>
    have l := ih (by intro i hl hu; apply h <;> omega)
    have u := h k (by omega) (by omega)
    rw [total,total]
    omega

theorem total_double (k : Nat) (f : Int → Int) :
    total k (fun c => 2*f c) = 2*total k f := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    simp only [total,ih]
    omega

theorem total_hit {n : Int} (hn : 0 < n) (s : Step) :
    total n.toNat (fun c => hit n c s) = (vert [s] : Int) := by
  have e := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  cases s with
  | H r b =>
    simpa [vert,hori,transpose,hit] using total_zero n.toNat
  | V j b =>
    have eq : total n.toNat (fun c => hit n c (V j b))
        = total n.toNat (indicator (j%n)) := by
      apply total_ext
      intro c hl hu
      rw [e] at hu
      simp [hit,indicator,Int.emod_eq_of_lt hl hu]
    have lo := Int.emod_nonneg j (show n ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos j hn
    rw [eq,total_indicator lo (by omega)]
    rfl

theorem total_cost {n : Int} (hn : 0 < n) (w : Word) :
    total n.toNat (fun c => cost n c w) = (vert w : Int) := by
  induction w with
  | nil => exact total_zero n.toNat
  | cons s w ih =>
    change total n.toNat (fun c => hit n c s + cost n c w) = _
    rw [total_add,total_hit hn,ih]
    cases s <;> simp [vert,hori,transpose]

-- 每张被选中的好行只读一次，而且一次读取对所有保留列同时成立。
theorem occurs_once {n r t : Int} {w : Word} {rows cols : List Int}
    {x : Int → Int → Int}
    (lay : Layout n t rows cols x)
    (valid : validRows n w)
    (net : ∀ i, 0 ≤ i → i < n → vx n i w = if i ∈ rows then 1 else 0)
    (hr : r ∈ rows) (free : clean n r t w) :
    occ r true w = 1 := by
  have h := lay.canonical r hr
  have e := net r h.1 h.2
  have z : occ r false w = 0 := by
    have a := occ_nonneg r false w
    have b : ¬ 0 < occ r false w := by
      intro pos
      have u := lay.positive
      exact free r (occ_positive.mp pos) 0 (by omega) (by omega) (by simp)
    omega
  rw [vx_occ h valid,z,if_pos hr] at e
  omega

theorem read_at {n c t : Int} {w : Word} {rows cols chosen : List Int}
    {x : Int → Int → Int}
    (hn : 2*t < n) (lay : Layout n t rows cols x)
    (valid : validRows n w) (done : Realizes n rows x w)
    (net : ∀ i, 0 ≤ i → i < n → vx n i w = if i ∈ rows then 1 else 0)
    (zero : ∀ j, vy n j w = 0)
    (picked : ∀ r, r ∈ chosen → r ∈ rows ∧ clean n r t w)
    (cheap : cost n c w ≤ 2*t+1) :
    Reads n c (fun r => x r c) chosen 0 w := by
  intro a r b he h
  subst w
  have good := picked r h
  have q := clear_side lay good.1 valid net good.2
  have pos := lay.positive
  rw [Int.zero_add]
  exact lock_vector (by omega) q.1 q.2 zero (near_fixed hn lay done good.1) c cheap

#print axioms read_at
#print axioms total_cost
end LoopLock

namespace LoopLock
open Step

-- 选择每个可读向量的一条好行作为 chosen。遗漏向量各取一行放入 extra。
-- bad 集合由遗漏向量的全部副本构成。图端的两条静态稀疏性分别是
-- 每列至多两个 1，以及遗漏向量的总重量不超过其副本数。
structure Selection (n t : Int) (rows : List Int) (x : Int → Int → Int)
    (w : Word) (chosen extra bad : List Int) : Prop where
  picked : ∀ r, r ∈ chosen → r ∈ rows ∧ clean n r t w
  sparse : ∀ c, 0 ≤ c → c<n → mass (fun r => x r c) chosen ≤ 2
  dirty : ∀ r, r ∈ bad → ¬clean n r t w
  subset : ∀ r, r ∈ bad → r ∈ rows
  diff : distinct bad
  weight : total n.toNat (fun c => mass (fun r => x r c) extra) ≤ (bad.length : Int)

def tour (n : Int) (x : Int → Int → Int) (order : List Int) : Int :=
  total n.toNat (fun c => trip (fun r => x r c) 0 order)

-- 精确保距归约的反向接口。输出次序是按实际时间读取的序列，再补遗漏点。
-- 先给出无重复、恰好读到全部所选行，随后给出含补点代价的总长上界。
theorem decode {n t : Int} {w : Word} {rows cols chosen extra bad : List Int}
    {x : Int → Int → Int}
    (hn : 2*t < n) (short : (w.length : Int)+1 < n)
    (size : cols.length ≤ rows.length)
    (lay : Layout n t rows cols x) (diff : distinct rows)
    (valid : validRows n w) (done : Realizes n rows x w)
    (sel : Selection n t rows x w chosen extra bad) :
    distinct (scan chosen w) ∧ (∀ r, r ∈ scan chosen w ↔ r ∈ chosen) ∧
    (rows.length : Int) + tour n x (scan chosen w ++ extra) ≤ (w.length : Int) := by
  have pos := lay.positive
  have natn := Int.toNat_of_nonneg (show 0 ≤ n by omega)
  have net := tight_rows short size lay diff done
  have zero := tight_cols (by omega) (by omega) done
  have once : ∀ r, r ∈ chosen → occ r true w = 1 := by
    intro r hr
    have e := sel.picked r hr
    exact occurs_once lay valid net e.1 e.2
  have nodup := scan_distinct (chosen:=chosen) (w:=w)
    (fun r hr => by rw [once r hr]; omega)
  have scan_iff : ∀ r, r ∈ scan chosen w ↔ r ∈ chosen := by
    intro r
    constructor
    · exact fun h => (scan_mem.mp h).1
    · intro hr
      exact scan_mem.mpr ⟨hr,occ_positive.mp (by rw [once r hr]; omega)⟩
  refine ⟨nodup,scan_iff,?_⟩
  have perCol : ∀ c, 0 ≤ c → c<n →
      trip (fun r => x r c) 0 (scan chosen w) ≤ cost n c w := by
    intro c hl hu
    by_cases cheap : cost n c w ≤ 2*t+1
    · have rd := read_at hn lay valid done net zero sel.picked cheap
      exact trip_cheap rd (by rw [zero,Int.add_zero])
    · have le := mass_subset (fun r => x r c) nodup (fun r hr => (scan_iff r).mp hr)
      have l := sel.sparse c hl hu
      have u := trip_sparse (Int.le_trans le l)
      omega
  have totalBound : tour n x (scan chosen w ++ extra) ≤
      total n.toNat (fun c => cost n c w + 2*mass (fun r => x r c) extra) := by
    apply total_le
    intro c hl hu
    rw [natn] at hu
    have a := perCol c hl hu
    have b := trip_append (fun r => x r c) 0 (scan chosen w) extra
    omega
  rw [total_add,total_cost (by omega),total_double] at totalBound
  have wt := sel.weight
  have badle := dirty_le lay sel.diff sel.subset sel.dirty
  have pay := budget (by omega) diff lay.canonical valid net
  omega

#print axioms decode
end LoopLock
