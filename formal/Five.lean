-- SPDX-License-Identifier: MIT
import FiveCore

namespace Five
open TileCharge Physical
set_option maxHeartbeats 1400000

def outer : List V := top ++ low ++ [north,west]

theorem valid {i : V} (m : i ∈ outer) : src i = i ∧ emb i ≠ β := by
  simp only [outer,top,low,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem cost {us : List V} (h : Walk corner src corner us id corner)
    (visitsOut : List V) (seen : ∀ i, i ∈ visitsOut → i ∈ outer ∧ i ∈ corner::us)
    (ok : Unique (region ++ visitsOut.map emb))
    (delta : Nat) (add : delta = 0 ∨ delta = 2 ∧ north ∉ corner::us) :
    8 + delta + 2 * visitsOut.length ≤ us.length := by
  obtain ⟨rs,rev,_,_⟩ := h.reverse
  obtain ⟨a,back,ha,_⟩ := rev.transfer (a:=id) (fun _ => rfl)
  obtain ⟨c,forward,hc,vis⟩ := h.transfer ha
  have inj := inj_last back (fun _ _ eq => eq)
  have init := initial ha
  have fin := finalEq hc
  let xs := names src corner us
  have runF : Run β a xs c := forward
  have vF : visits β a xs = (corner::us).map emb := vis

  have A : 8 + delta ≤ bill region xs := by
    have need8 := init_cost init fin
    rw [← need8]
    rcases add with eq | ⟨eq,none⟩
    · subst delta
      exact runF.need_le region (by decide)
    subst delta
    have cornerEq : a β = β := ha corner
    obtain ⟨t,mem,high⟩ := extra runF init fin inj (by rw [cornerEq]; decide) (by
      intro z m
      rw [vF] at m
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
      constructor
      · exact fun e => none ((show i = north from emb_inj e) ▸ mi)
      · exact Int.ofNat_lt.mpr i.2.isLt)
    exact runF.excess region (by decide) t mem high
  have B : 2 * visitsOut.length ≤ bill (visitsOut.map emb) xs := by
    clear ok
    induction visitsOut with
    | nil => exact Nat.le_refl 0
    | cons i vs ih =>
      obtain ⟨mi,si⟩ := seen i (by simp)
      obtain ⟨fi,ni⟩ := valid mi
      have ia := ha i
      rw [fi] at ia
      have ic : c (emb i) = emb i := hc i
      have touched := runF.touched (emb i) ni inj (by
        rw [ia,vF]
        exact List.mem_map.mpr ⟨i,si,rfl⟩)
      have paid := runF.fixed (emb i) ni (ia.trans ic.symm) touched
      have tail := ih (fun j m => seen j (by simp [m]))
      rw [List.map_cons,bill,List.length_cons]
      omega
  have up := bill_le_length _ xs ok
  rw [bill_append,show xs.length = us.length from length_names _ _ _] at up
  omega

noncomputable def decU (s : List Cell) : Decidable (Unique s) := by
  induction s with
  | nil => exact isTrue True.intro
  | cons x s ih =>
    change Decidable (x ∉ s ∧ Unique s)
    let _ : Decidable (Unique s) := ih
    infer_instance

attribute [local instance] decU
theorem distinct {a b : V} (ma : a ∈ top) (mb : b ∈ low) :
    Unique (region ++ [a,b,north].map emb) ∧
    Unique (region ++ [a,b,west].map emb) ∧
    Unique (region ++ [a,b,north,west].map emb) := by
  simp only [top,low,List.mem_cons,List.not_mem_nil,or_false] at ma mb
  rcases ma with rfl|rfl <;> rcases mb with rfl|rfl|rfl <;>
    decide

theorem distance {us : List V} (h : Walk corner src corner us id corner) :
    14 ≤ us.length ∧ (us.length < 16 → west ∉ corner::us) := by
  obtain ⟨⟨a,ma,sa⟩,⟨b,mb,sb⟩,one⟩ := forced h
  have ta : a ∈ outer := by simp [outer,top,low] at ma ⊢; exact ma.elim Or.inl (fun e => Or.inr (.inl e))
  have tb : b ∈ outer := by simp [outer,top,low] at mb ⊢; rcases mb with rfl|rfl|rfl <;> decide
  have tn : north ∈ outer := by decide
  have tw : west ∈ outer := by decide
  obtain ⟨un,uw,ub⟩ := distinct ma mb
  by_cases sn : north ∈ corner::us
  · have bound := cost h [a,b,north] (by
      intro i m
      simp at m
      rcases m with rfl|rfl|rfl
      · exact ⟨ta,sa⟩
      · exact ⟨tb,sb⟩
      · exact ⟨tn,sn⟩) un 0 (.inl rfl)
    refine ⟨bound,?_⟩
    intro lt sw
    have large : 16 ≤ us.length := cost h [a,b,north,west] (by
      intro i m
      simp at m
      rcases m with rfl|rfl|rfl|rfl
      · exact ⟨ta,sa⟩
      · exact ⟨tb,sb⟩
      · exact ⟨tn,sn⟩
      · exact ⟨tw,sw⟩) ub 0 (.inl rfl)
    omega

  · have sw := one.resolve_left sn
    have large : 16 ≤ us.length := cost h [a,b,west] (by
      intro i m
      simp at m
      rcases m with rfl|rfl|rfl
      · exact ⟨ta,sa⟩
      · exact ⟨tb,sb⟩
      · exact ⟨tw,sw⟩) uw 2 (.inr ⟨rfl,sn⟩)
    exact ⟨by omega,fun lt => False.elim (by omega)⟩

def Proper : Prop := ∀ {x y : V} {C D : G} {pre mid post other : List V},
    long = (pre ++ mid) ++ post →
    Walk corner src corner pre C x → Walk corner C x mid D y →
    Walk corner D y post id corner → mid.length < long.length →
    Walk corner C x other D y → mid.length ≤ other.length

theorem subpaths : Proper := by
  intro x y C D pre mid post other split left center right smaller new
  exact Walk.all_proper (d:=west) (head:=long.drop 1)
    (tail:=((corner::long).reverse.drop 2)) rfl rfl
    (fun _ alt => (distance alt).2) split left center right smaller new

theorem witness :
    Walk corner src corner short id corner ∧ short.length = 14 ∧
    (∀ us, Walk corner src corner us id corner → short.length ≤ us.length) ∧
    Walk corner src corner long id corner ∧ long.length = 16 ∧ Proper :=
  ⟨short_ok,rfl,fun _ h => (distance h).1,long_ok,rfl,subpaths⟩

#print axioms witness
end Five

