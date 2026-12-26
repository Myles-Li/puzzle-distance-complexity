-- SPDX-License-Identifier: MIT
-- 标准单位步归约的列表与图基础。全文件只依赖 Lean 自带 Init 及同目录前件。
import LoopLock
namespace LoopLock

theorem mem_cat {α : Type} {u : α} {a b : List α} :
    u ∈ a ++ b ↔ u ∈ a ∨ u ∈ b := by
  induction a with
  | nil => simp
  | cons i a ih => simp [ih,or_assoc]

theorem distinct_cat {a b : List Int} :
    distinct (a++b) ↔ distinct a ∧ distinct b ∧ (∀ v, v ∈ a → v ∉ b) := by
  induction a with
  | nil => simp [distinct]
  | cons r a ih =>
    change distinct (r::(a++b)) ↔ _
    rw [distinct,distinct,ih]
    constructor
    · rintro ⟨h,ha,hb,sep⟩
      refine ⟨⟨fun hm => h (mem_cat.mpr (Or.inl hm)),ha⟩, hb, ?_⟩
      intro v hv
      cases List.mem_cons.mp hv with
      | inl eq => subst v; exact fun hm => h (mem_cat.mpr (Or.inr hm))
      | inr m => exact sep v m
    · rintro ⟨⟨hr,ha⟩,hb,sep⟩
      exact ⟨fun hm => (mem_cat.mp hm).elim hr (sep r (List.mem_cons_self _ _)),ha,hb,
        fun v hv => sep v (List.mem_cons.mpr (Or.inr hv))⟩

theorem subset_size {xs ys : List Int} (diff : distinct xs)
    (sub : ∀ i, i ∈ xs → i ∈ ys) : xs.length ≤ ys.length := by
  exact packing (R:=fun i j => i=j) diff (fun r hr => ⟨r,sub r hr,rfl⟩)
    (fun _ _ _ _ _ h g => h.trans g.symm)

-- 一个点序恰好枚举顶点表中的所有点，各枚举一次。
structure Order (vertices order : List Int) : Prop where
  diff : distinct order
  members : ∀ i, i ∈ order ↔ i ∈ vertices

theorem Order.len {vs xs : List Int} (h : Order vs xs) (d : distinct vs) :
    xs.length = vs.length := by
  have a := subset_size h.diff (fun i => (h.members i).mp)
  have b := subset_size d (fun i => (h.members i).mpr)
  omega

theorem distinct_map {f : Int → Int} {xs : List Int}
    (d : distinct xs)
    (inj : ∀ i j, i ∈ xs → j ∈ xs → f i = f j → i = j) :
    distinct (xs.map f) := by
  induction xs with
  | nil => simp [distinct]
  | cons i xs ih =>
    have sub : ∀ j, j ∈ xs → j ∈ i::xs := fun _ hj => List.mem_cons.mpr (Or.inr hj)
    rw [List.map_cons,distinct]
    refine ⟨?_, ih d.2 (fun u v hu hv => inj u v (sub _ hu) (sub _ hv))⟩
    intro h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp h
    have e := inj j i (sub _ hj) (List.mem_cons_self _ _) he
    exact d.1 (e ▸ hj)

theorem map_inj {f : Int → Int} {xs : List Int} (d : distinct (xs.map f)) :
    ∀ i j, i ∈ xs → j ∈ xs → f i = f j → i = j := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    rw [List.map_cons,distinct] at d
    intro i j hi hj e
    cases List.mem_cons.mp hi with
    | inl u =>
      subst i
      cases List.mem_cons.mp hj with
      | inl v => exact v.symm
      | inr v => exact False.elim (d.1 (List.mem_map.mpr ⟨j,v,e.symm⟩))
    | inr u =>
      cases List.mem_cons.mp hj with
      | inl v =>
        subst j
        exact False.elim (d.1 (List.mem_map.mpr ⟨i,u,e⟩))
      | inr v => exact ih d.2 i j u v e

theorem map_equiv {f : Int → Int} {xs ys : List Int}
    (eq : ∀ v, v ∈ xs ↔ v ∈ ys) :
    ∀ v, v ∈ xs.map f ↔ v ∈ ys.map f := by
  intro v
  rw [List.mem_map,List.mem_map]
  constructor
  · rintro ⟨i,hi,e⟩; exact ⟨i,(eq i).mp hi,e⟩
  · rintro ⟨i,hi,e⟩; exact ⟨i,(eq i).mpr hi,e⟩

def isum {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x::xs => f x + isum f xs

theorem isum_cat {α : Type} (f : α → Int) (a b : List α) :
    isum f (a++b) = isum f a + isum f b := by
  induction a with
  | nil => simp [isum]
  | cons x a ih => simp [isum,ih,Int.add_assoc]

theorem isum_ext {α : Type} {f g : α → Int} {xs : List α}
    (eq : ∀ i, i ∈ xs → f i = g i) : isum f xs = isum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [isum,isum,eq x (List.mem_cons_self _ _),
        ih (fun i hi => eq i (List.mem_cons.mpr (Or.inr hi)))]

theorem isum_const {α : Type} (d : Int) (xs : List α) :
    isum (fun _ => d) xs = (xs.length : Int)*d := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    rw [isum,ih,List.length_cons,Nat.succ_eq_add_one,Int.ofNat_add,Int.add_mul]
    simp [Int.add_comm]

theorem isum_add {α : Type} (f g : α → Int) (xs : List α) :
    isum (fun x => f x+g x) xs = isum f xs+isum g xs := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum,ih]; omega

theorem isum_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    isum (fun x => isum (f x) ys) xs = isum (fun y => isum (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [isum,isum_const]
  | cons i xs ih =>
    simp only [isum,ih,isum_add]

theorem isum_indicator {vs : List Int} (d : distinct vs) (u : Int) :
    isum (fun v => if v=u then 1 else 0) vs = if u ∈ vs then 1 else 0 := by
  induction vs with
  | nil => simp [isum]
  | cons v vs ih =>
    rw [isum,ih d.2]
    by_cases e : u=v
    · subst v; simp [d.1]
    · simp [e,Ne.symm e]

theorem total_shift (s : Nat) (f : Int → Int) :
    total (s+1) f = f 0 + total s (fun i => f (i+1)) := by
  induction s with
  | zero => simp [total]
  | succ s ih =>
    change f (s.succ : Int) + total (s+1) f =
      f 0 + (f ((s : Int)+1) + total s (fun i => f (i+1)))
    rw [ih,Nat.succ_eq_add_one,Int.ofNat_add]
    simp only [Int.ofNat_one]
    omega

theorem total_isum {α : Type} (k : Nat) (xs : List α) (f : Int → α → Int) :
    total k (fun c => isum (f c) xs) = isum (fun x => total k (fun c => f c x)) xs := by
  induction xs with
  | nil => simp [isum,total_zero]
  | cons i xs ih =>
    simp only [isum,total_add,ih]

-- 列类型为端点对。原边给两个点共享，私有补位用相同端点。
abbrev Slot := Int × Int

def bit (u : Int) (s : Slot) : Int := if u=s.1 ∨ u=s.2 then 1 else 0

theorem binary_bit (u : Int) (s : Slot) : bit u s=0 ∨ bit u s=1 := by
  unfold bit
  split <;> simp

theorem bit_sum_le {vs : List Int} (d : distinct vs) (s : Slot) :
    isum (fun u => bit u s) vs ≤ 2 := by
  by_cases e : s.1 = s.2
  · have h : isum (fun u => bit u s) vs =
        isum (fun u => if u=s.1 then 1 else 0) vs := by
      apply isum_ext; intro u _; simp [bit,e]
    rw [h,isum_indicator d]
    split <;> omega
  · have h : isum (fun u => bit u s) vs =
        isum (fun u => (if u=s.1 then 1 else 0)+(if u=s.2 then 1 else 0)) vs := by
      apply isum_ext
      intro u _
      by_cases h : u=s.1
      · subst u; simp [bit,e]
      · simp [bit,h]
    rw [h,isum_add,isum_indicator d,isum_indicator d]
    split <;> split <;> omega

theorem bit_sum_eq {vs : List Int} (d : distinct vs) {s : Slot}
    (h : s.1 ∈ vs ∧ s.2 ∈ vs ∧ s.1 ≠ s.2) :
    isum (fun u => bit u s) vs = 2 := by
  have he : isum (fun u => bit u s) vs =
      isum (fun u => (if u=s.1 then 1 else 0)+(if u=s.2 then 1 else 0)) vs := by
    apply isum_ext
    intro u _
    by_cases hu : u=s.1
    · subst u; simp [bit,h.2.2]
    · simp [bit,hu]
  rw [he,isum_add,isum_indicator d,isum_indicator d,if_pos h.1,if_pos h.2.1]
  rfl

-- 原始输入是显式点表、边表和最大度界。每条无向边取任一顺序，
-- 但两个方向合计只允许出现一次。
def adjacent (es : List Slot) (u v : Int) : Prop := (u,v) ∈ es ∨ (v,u) ∈ es

instance decAdjacent (es : List Slot) (u v : Int) : Decidable (adjacent es u v) := by
  unfold adjacent
  infer_instance

def noRepeat : List Slot → Prop
  | [] => True
  | s::es => ¬ adjacent es s.1 s.2 ∧ noRepeat es

def degree (es : List Slot) (v : Int) : Int := isum (bit v) es

structure Graph (vs : List Int) (es : List Slot) (cap : Nat) : Prop where
  cap_ge : 2 ≤ cap
  points : distinct vs
  endpoints : ∀ s, s ∈ es → s.1 ∈ vs ∧ s.2 ∈ vs ∧ s.1 ≠ s.2
  simple : noRepeat es
  degree_bound : ∀ v, v ∈ vs → degree es v ≤ (cap : Int)

theorem handshake {vs : List Int} {es : List Slot} {cap : Nat} (g : Graph vs es cap) :
    isum (degree es) vs = 2*(es.length : Int) := by
  unfold degree
  rw [isum_exchange vs es bit]
  have h := isum_ext (xs:=es) (f:=fun s => isum (fun u => bit u s) vs)
    (g:=fun _ => 2) (fun s hs => bit_sum_eq g.points (g.endpoints s hs))
  rw [h,isum_const,Int.mul_comm]

#print axioms handshake
end LoopLock
