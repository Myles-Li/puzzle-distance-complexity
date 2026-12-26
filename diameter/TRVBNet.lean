-- SPDX-License-Identifier: MIT
-- 由二入二出有向图生成下游 Junction.Net。权值独立传入。
-- 根出侧的双边为编号 0 的 P 与另一条 E。E 拆成编号 1、2 的两个半管。
import TRVBEnum
namespace DirectedTRVB
open Hub Tube CutTree Marked Junction
variable {W : Type} [DecidableEq W] (e : Enum W) (d : Digraph W)

def idHub (a : Hub W) := pos a (hubs e)
def idPipe (t : Tube W) := 3 + pos t (ordinary e)
def P : Nat := 0
def Q (i : Bool) : Nat := if i then 2 else 1

def rest := (ordinary e).map (idPipe e)
def remaining (i : Bool) := Q (!i) :: rest e
def ids := P :: Q false :: Q true :: rest e

-- 在虚拟图中，未被付费根接入的那个半管代替原本完整的 E。
def virtualPipe (i : Bool) (t : Tube W) : Nat :=
  if t = root then P else if t = cut then Q (!i) else idPipe e t

theorem hub_inj : Injective (idHub e) :=
  fun {a b} => pos_inj (all_hubs e a) (all_hubs e b)

theorem ordinary_inj {a b : Tube W} (ha : a ∈ ordinary e) (hb : b ∈ ordinary e)
    (eq : idPipe e a = idPipe e b) : a = b :=
  pos_inj ha hb (Nat.add_left_cancel eq)

theorem in_rest {j : Nat} (h : j ∈ rest e) : 3 ≤ j := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  unfold idPipe
  omega

theorem not_P : P ∉ rest e := fun h => (by have := in_rest e h; unfold P at this; omega)
theorem not_Q (i : Bool) : Q i ∉ rest e := by
  intro h
  have := in_rest e h
  cases i <;> simp [Q] at this

theorem rest_clean : distinct (rest e) :=
  apart_map (ordinary_clean e) (fun _ ha _ hb => ordinary_inj e ha hb)

theorem ids_clean : distinct (ids e) := by
  have p := not_P e
  have f := not_Q e false
  have t := not_Q e true
  exact ⟨fun h => by
    rcases List.mem_cons.mp h with h | h
    · contradiction
    rcases List.mem_cons.mp h with h | h
    · contradiction
    · exact p h,
    (fun h => f ((List.mem_cons.mp h).resolve_left (by decide))),t,rest_clean e⟩

theorem remaining_clean (i : Bool) : distinct (remaining e i) :=
  ⟨not_Q _ _,rest_clean _⟩

theorem ids_len : (ids e).length = 3 * count e + 2 := by
  have h := ordinary_len e
  simp only [ids,rest,List.length_cons,List.length_map]
  omega

theorem remaining_len (i : Bool) : (remaining e i).length = 3 * count e := by
  rw [remaining,List.length_cons,rest,List.length_map]
  exact ordinary_len e

theorem P_seed (i : Bool) : P ∉ remaining e i := by
  intro h
  exact not_P e ((List.mem_cons.mp h).resolve_left (by cases i <;> decide))

theorem Q_seed (i : Bool) : Q i ∉ remaining e i := by
  intro h
  exact not_Q e i ((List.mem_cons.mp h).resolve_left (by cases i <;> decide))

theorem virtual_inj (i : Bool) : Injective (virtualPipe e i) := by
  intro a b eq
  by_cases ar : a = root
  · subst a
    by_cases br : b = root
    · exact br.symm
    by_cases bc : b = cut
    · subst b
      cases i <;> simp [virtualPipe,root,cut,P,Q] at eq
    · simp [virtualPipe,br,bc,P,idPipe] at eq
      omega
  by_cases br : b = root
  · subst b
    by_cases ac : a = cut
    · subst a
      cases i <;> simp [virtualPipe,root,cut,P,Q] at eq
    · simp [virtualPipe,ar,ac,P,idPipe] at eq
      omega
  by_cases ac : a = cut
  · by_cases bc : b = cut
    · exact ac.trans bc.symm
    · simp only [virtualPipe,if_neg ar,if_neg br,if_pos ac,if_neg bc] at eq
      exact False.elim (not_Q e (!i) (eq.symm ▸ List.mem_map.mpr
        ⟨b,(ordinary_iff e b).mpr ⟨br,bc⟩,rfl⟩))
  by_cases bc : b = cut
  · simp only [virtualPipe,if_neg ar,if_neg br,if_neg ac,if_pos bc] at eq
    exact False.elim (not_Q e (!i) (eq ▸ List.mem_map.mpr
      ⟨a,(ordinary_iff e a).mpr ⟨ar,ac⟩,rfl⟩))
  simp only [virtualPipe,if_neg ar,if_neg br,if_neg ac,if_neg bc] at eq
  exact ordinary_inj e ((ordinary_iff e _).mpr ⟨ar,ac⟩)
    ((ordinary_iff e _).mpr ⟨br,bc⟩) eq

theorem virtual_all (i : Bool) (j : Nat) (h : j ∈ remaining e i) :
    ∃ x, virtualPipe e i x = j := by
  rcases List.mem_cons.mp h with h | h
  · subst j
    exact ⟨cut,by simp [virtualPipe,root,cut]⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨ar,ac⟩ := (ordinary_iff e _).mp ha
    exact ⟨a,by simp [virtualPipe,ar,ac]⟩

theorem virtual_left (i : Bool) (t : Tube W) :
    virtualPipe e i t ∈ remaining e i ↔ t ≠ root := by
  constructor
  · intro h ht
    subst t
    simp only [virtualPipe,if_pos rfl] at h
    exact P_seed e i h
  · intro h
    simp only [virtualPipe,if_neg h,remaining,List.mem_cons]
    by_cases hc : t = cut
    · simp [hc]
    · rw [if_neg hc]
      exact Or.inr (List.mem_map.mpr ⟨t,(ordinary_iff e _).mpr ⟨h,hc⟩,rfl⟩)

def encode (tag : Hub W → Tube W → Nat) (cost : Nat → Nat) : Net where
  legs j := match atPos (hubs e) j with
    | none => []
    | some a => (arms d a).map (tag a)
  weight := cost

theorem encoded (tag : Hub W → Tube W → Nat) (cost : Nat → Nat) (a : Hub W) :
    (encode e d tag cost).legs (idHub e a) = (arms d a).map (tag a) := by
  simp [encode,idHub,lookup (all_hubs e a)]

theorem legal (tag : Hub W → Tube W → Nat) (cost : Nat → Nat) (j : Nat)
    (h : ((encode e d tag cost).legs j).length = 4) :
    ∃ a, idHub e a = j := by
  cases ha : atPos (hubs e) j with
  | none => simp [encode,ha] at h
  | some a => exact ⟨a,at_inverse (hubs_clean e) ha⟩

def virtualNet (cost : Nat → Nat) (i : Bool) :=
  encode e d (fun _ => virtualPipe e i) cost

def chart (cost : Nat → Nat) (i : Bool) :
    Chart (arms d) root (virtualNet e d cost i) (remaining e i) where
  hub := idHub e
  pipe := virtualPipe e i
  hubInj := hub_inj e
  pipeInj := virtual_inj e i
  known := legal e d _ _
  legs := encoded e d _ _
  all := virtual_all e i
  left := virtual_left e i
  unique := remaining_clean e i

def readArcs (vs : List Nat) (x : Edge W) : Bool :=
  decide (idHub e (arc x) ∈ vs)

theorem read_iff (vs : List Nat) (x : Edge W) :
    idHub e (arc x) ∈ vs ↔ readArcs e vs x = true := by simp [readArcs]

variable {e d} {cost : Nat → Nat} {i : Bool} {vs : List Nat} {k : Edge W → Bool}

theorem virtual_reverse (tr : Tree (virtualNet e d cost i) (remaining e i) vs) :
    Orbit d (readArcs e vs) :=
  contract ((chart e d cost i).joined tr) ((chart e d cost i).cuts tr) (read_iff e vs)

theorem virtual_forward (h : Orbit d k) (e : Enum W) (cost : Nat → Nat) (i : Bool) :
    ∃ vs, Tree (virtualNet e d cost i) (remaining e i) vs ∧
      vs.length = count e ∧ (∀ a, idHub e a ∈ vs ↔ kept k a) := by
  obtain ⟨ws,tr,len,mem⟩ := (chart e d cost i).order (expand h) (four d)
    (selection e k) (selected e h.1) (by rw [selection_len,remaining_len]; exact Nat.le_refl _)
  exact ⟨ws,tr,len.trans (selection_len e k),mem⟩



-- 当 b 是保底真值变量的外弧编号时，vᵢ 破碎表示保底变量等于 i。
def outer (b : Bool) : Edge W := (none,b)
def tip (b i : Bool) : Edge W := (none,if i then b else !b)

def physicalPipe (e : Enum W) (b : Bool) (a : Hub W) : Tube W → Nat :=
  if a = arc (tip b false) then virtualPipe e true else virtualPipe e false

def net (e : Enum W) (d : Digraph W) (b : Bool) (cost : Nat → Nat) : Net :=
  encode e d (physicalPipe e b) cost

theorem cut_pair (d : Digraph W) (b : Bool) (a : Hub W) :
    cut ∈ arms d a ↔ a = arc (tip b false) ∨ a = arc (tip b true) := by
  cases a with
  | p | q => simp [arms,cut]
  | arc x =>
    obtain ⟨v,t⟩ := x
    cases h : d.target (v,t) <;> cases v <;> cases b <;> cases t <;>
      simp [cut,arms,attach,tip,h]

theorem tip_tag (e : Enum W) (b i : Bool) :
    physicalPipe e b (arc (tip b i)) = virtualPipe e (!i) := by
  cases b <;> cases i <;> simp [physicalPipe,tip]

theorem tip_legs (e : Enum W) (d : Digraph W) (b i : Bool) (cost : Nat → Nat) :
    let l := (net e d b cost).legs (idHub e (arc (tip b i)))
    P ∈ l ∧ Q i ∈ l := by
  dsimp only [net]
  rw [encoded,tip_tag]
  constructor
  · exact List.mem_map.mpr ⟨root,by simp [root,arms,tip],by simp [virtualPipe]⟩
  · exact List.mem_map.mpr ⟨cut,(cut_pair d b _).mpr
      (by cases i <;> simp),by simp [virtualPipe,root,cut]⟩

theorem unchanged (e : Enum W) (d : Digraph W) (b i : Bool)
    (a : Hub W) (ne : a ≠ arc (tip b i)) (cost : Nat → Nat) :
    (net e d b cost).legs (idHub e a) =
      (virtualNet e d cost i).legs (idHub e a) := by
  unfold net virtualNet
  rw [encoded,encoded]
  by_cases eq : a = arc (tip b (!i))
  · subst a
    rw [tip_tag,Bool.not_not]
  have avoid : cut ∉ arms d a := by
    intro h
    rcases (cut_pair d b a).mp h with he | he
    · cases i
      · exact ne he
      · exact eq he
    · cases i
      · exact eq he
      · exact ne he
  have agree (x : Tube W) (hx : x ∈ arms d a) :
      physicalPipe e b a x = virtualPipe e i x := by
    have nx : x ≠ cut := fun he => avoid (he ▸ hx)
    unfold physicalPipe
    split <;> simp [virtualPipe,nx]
  generalize hl : arms d a = l at agree ⊢
  clear hl
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.map_cons,List.map_cons,agree x (by simp),ih
      (fun y hy => agree y (List.mem_cons_of_mem _ hy))]

variable {b : Bool}

theorem missing (tr : Tree (net e d b cost) (remaining e i) vs) :
    idHub e (arc (tip b i)) ∉ vs :=
  CutTree.avoid tr (remaining_clean _ _) (tip_legs e d b i cost).1
    (tip_legs e d b i cost).2 (P_seed _ _) (Q_seed _ _) (by cases i <;> decide)

theorem unsplit (tr : Tree (net e d b cost) (remaining e i) vs) :
    Tree (virtualNet e d cost i) (remaining e i) vs := by
  apply CutTree.transport tr
  intro j hj
  obtain ⟨a,rfl⟩ := legal e d _ _ j (four_legs tr j hj)
  exact unchanged e d b i a (fun h => missing tr (h ▸ hj)) cost

theorem split (tr : Tree (virtualNet e d cost i) (remaining e i) vs)
    (no : idHub e (arc (tip b i)) ∉ vs) :
    Tree (net e d b cost) (remaining e i) vs := by
  apply CutTree.transport tr
  intro j hj
  obtain ⟨a,rfl⟩ := legal e d _ _ j (four_legs tr j hj)
  exact (unchanged e d b i a (fun h => no (h ▸ hj)) cost).symm

theorem tip_value (ho : Out k) (b i : Bool) :
    k (tip b i) ≠ true ↔ k (outer b) = !i := by
  cases i
  · have tp : (tip b false : Edge W) = partner (outer b) := rfl
    rw [tp,out_not ho]
    cases k (outer b) <;> decide
  · change k (outer b) ≠ true ↔ k (outer b) = false
    cases k (outer b) <;> decide

-- 反向解码是可执行的。不要求输入解选择固定的 P 端，也不假定标记位有两个可行值。
theorem reverse (tr : Tree (net e d b cost) (remaining e i) vs) :
    Orbit d (readArcs e vs) ∧ readArcs e vs (outer b) = !i ∧
    vs.length = count e ∧ distinct vs := by
  have h := virtual_reverse (unsplit tr)
  refine ⟨h,(tip_value h.1 b i).mp (fun hc =>
    missing tr ((read_iff e vs _).mpr hc)),?_,CutTree.unique tr (remaining_clean _ _)⟩
  have q := tr.count
  rw [remaining_len] at q
  omega

theorem forward (e : Enum W) (cost : Nat → Nat) (ho : Orbit d k)
    (value : k (outer b) = !i) :
    ∃ vs, Tree (net e d b cost) (remaining e i) vs ∧ vs.length = count e ∧
      (∀ a, idHub e a ∈ vs ↔ kept k a) := by
  obtain ⟨vs,tr,len,mem⟩ := virtual_forward ho e cost i
  have no : idHub e (arc (tip b i)) ∉ vs := by
    intro hv
    exact (tip_value ho.1 b i).mpr value ((mem _).mp hv)
  exact ⟨vs,split tr no,len,mem⟩

theorem branches (e : Enum W) (d : Digraph W) (b i : Bool) (cost : Nat → Nat) :
    (∃ vs, Tree (net e d b cost) (remaining e i) vs ∧ vs.length = count e) ↔
    ∃ k, Orbit d k ∧ k (outer b) = !i := by
  constructor
  · rintro ⟨vs,tr,_⟩
    exact ⟨readArcs e vs,(reverse tr).1,(reverse tr).2.1⟩
  · rintro ⟨k,hk,val⟩
    obtain ⟨vs,tr,len,_⟩ := forward e cost hk val
    exact ⟨vs,tr,len⟩

end DirectedTRVB

