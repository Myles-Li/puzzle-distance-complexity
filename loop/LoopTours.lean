-- 对称二距离 TSP。单位边由 es 指定，非单位边代价为二。
-- 从圈在一条非单位边处切开，给出最少路径覆盖数的精确关系。
import LoopReader
namespace LoopLock.Tours

def tailVertex (u : Int) : List Int → Int
  | [] => u
  | v::vs => tailVertex v vs

-- 回路的非单位边数还要计入最后一个点回到首点的一条边。
def expensive (es : List Slot) : List Int → Nat
  | [] => 0
  | u::us => breaksFrom es u us + gap es (tailVertex u us) u

def cost (es : List Slot) (pi : List Int) : Nat := pi.length + expensive es pi

noncomputable def opt (vs : List Int) (es : List Slot) : Nat :=
  least (fun k => ∃ pi, Order vs pi ∧ cost es pi = k)

theorem opt_spec {vs : List Int} (d : distinct vs) (es : List Slot) :
    (∃ pi, Order vs pi ∧ cost es pi = opt vs es) ∧
    (∀ pi, Order vs pi → opt vs es ≤ cost es pi) := by
  have h := least_spec (p:=fun k => ∃ pi, Order vs pi ∧ cost es pi = k)
    ⟨cost es vs,vs,order_self d,rfl⟩
  exact ⟨h.1,fun pi o => h.2 _ ⟨pi,o,rfl⟩⟩

theorem opt_size {vs : List Int} (d : distinct vs) (es : List Slot) :
    vs.length ≤ opt vs es := by
  obtain ⟨pi,ord,e⟩ := (opt_spec d es).1
  rw [←e,cost,ord.len d]
  omega

theorem close_le (es : List Slot) (pi : List Int) : expensive es pi ≤ pieces es pi := by
  cases pi with
  | nil => exact Nat.le_refl _
  | cons u us =>
    have h := gap_le es (tailVertex u us) u
    simp only [expensive,pieces]
    omega

theorem close_bound {vs : List Int} (d : distinct vs) (es : List Slot) :
    opt vs es ≤ vs.length + pc vs es := by
  obtain ⟨pi,ord,h⟩ := pc_order d es
  have l := (opt_spec d es).2 _ ord
  rw [cost,ord.len d] at l
  have q := close_le es pi
  omega

theorem last_cat (u v : Int) (us vs : List Int) :
    tailVertex u (us++v::vs)=tailVertex v vs := by
  induction us generalizing u with
  | nil => rfl
  | cons x _ ih => exact ih x

theorem break_cat (es : List Slot) (u v : Int) (us vs : List Int) :
    breaksFrom es u (us++v::vs) =
      breaksFrom es u us + gap es (tailVertex u us) v + breaksFrom es v vs := by
  induction us generalizing u with
  | nil => simp [breaksFrom,tailVertex]
  | cons x xs ih =>
    change gap es u x + breaksFrom es x (xs++v::vs) =
      (gap es u x + breaksFrom es x xs) + gap es (tailVertex x xs) v + breaksFrom es v vs
    rw [ih]
    omega

theorem cut_available {es : List Slot} {u : Int} {us : List Int}
    (h : 0 < breaksFrom es u us) :
    ∃ xs v vs, us=xs++v::vs ∧ gap es (tailVertex u xs) v=1 := by
  induction us generalizing u with
  | nil => simp [breaksFrom] at h
  | cons x xs ih =>
    by_cases z : gap es u x=1
    · exact ⟨[],x,xs,rfl,z⟩
    · rw [breaksFrom] at h
      have gl := gap_le es u x
      obtain ⟨ys,v,vs,e,q⟩ := ih (u:=x) (by omega)
      exact ⟨x::ys,v,vs,congrArg (List.cons x) e,q⟩

theorem swap_order {vs xs ys : List Int} (o : Order vs (xs++ys)) : Order vs (ys++xs) := by
  have t := distinct_cat.mp o.diff
  refine ⟨distinct_cat.mpr ⟨t.2.1,t.1,fun i h g => t.2.2 i g h⟩,?_⟩
  intro i
  rw [←o.members,mem_cat,mem_cat,or_comm]

theorem open_bound {vs pi : List Int} (d : distinct vs) (es : List Slot)
    (ord : Order vs pi) : pc vs es ≤ max 1 (expensive es pi) := by
  have l := pc_le d es ord
  cases pi with
  | nil => simp [pieces] at l; omega
  | cons u us =>
    by_cases b : 0 < breaksFrom es u us
    · obtain ⟨xs,v,ys,e,q⟩ := cut_available b
      subst us
      have ord' := swap_order (xs:=u::xs) (ys:=v::ys) ord
      have r := pc_le d es ord'
      change pc vs es ≤ 1 + breaksFrom es v (ys++u::xs) at r
      rw [break_cat] at r
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      simp only [expensive,break_cat,last_cat,q]
      omega
    · simp only [pieces] at l
      exact Nat.le_trans (by omega) (Nat.le_max_left _ _)

-- 若最短回路恰好全是单位边，覆盖数仍为一。
theorem path_cover_identity {vs : List Int} {es : List Slot} (d : distinct vs)
    (m : 0 < vs.length) : pc vs es = max 1 (opt vs es - vs.length) := by
  obtain ⟨pi,o,e⟩ := (opt_spec d es).1
  have h := open_bound d es o
  rw [cost,o.len d] at e
  obtain ⟨xs,s,t⟩ := pc_order d es
  have r := pieces_pos (pi:=xs) (by rw [s.len d]; exact m) es
  have l := close_bound d es
  omega

#print axioms path_cover_identity
end LoopLock.Tours
