/- SPDX-License-Identifier: MIT
   具体投影逐步计费词到统一的完整标签钱包。-/
import PathTools
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

theorem ChargedGlue {A X : Type} {R : X → A → X → Prop} {x y z : X} {l r : List A}
    (p : Charged R x l y) (q : Charged R y r z) :
    Charged R x (l++r) z := by
  induction q with
  | root => simpa using p
  | snoc _ e ih => simpa [List.append_assoc] using Charged.snoc ih e

variable [DecidableEq T] {labels : List T} {m : Nat}
variable {bs bt : Board (Sub labels)} {cv ch : Cost (Sub labels)}

theorem one_tag (ok : Proper m bs z) (valid : InBoard m w) (adj : Adj z w) :
    ∃ c : Tag T, rule m labels (bs,z) c (scatter bs z w,w) ∧
      ∀ (i : T) (axis : Bool),
        count (some i,axis) [c] =
          if hi : i∈labels then price axis bs z w ⟨i,hi⟩ else 0 := by
  by_cases touched : ∃ i, bs i=w
  · obtain ⟨j,hit⟩ := touched
    refine ⟨(some j.val,vertical z w),⟨ok,valid,adj,rfl,rfl,Or.inr ⟨j,rfl⟩,?_⟩,?_⟩
    · intro i
      change bs i = w ↔ some j.val = some i.val
      constructor
      · intro he
        rw [ok.unique i j (he.trans hit.symm)]
      · intro he
        rw [←Subtype.eq (Option.some.inj he)]
        exact hit
    · intro i axis
      by_cases eq : i=j.val
      · subst i
        have mem := j.property
        by_cases ax : axis=vertical z w
        · subst axis; simp [count,price,toll,mem,hit]
        · simp [count,price,zero,mem,ax,Ne.symm ax]
      · by_cases mem : i∈labels
        · have ne : bs ⟨i,mem⟩ ≠ w := by
            intro he; exact eq (congrArg Subtype.val (ok.unique _ _ (he.trans hit.symm)))
          simp [count,eq,mem,price,ne,toll,zero]; split <;> simp [toll,ne,zero]
        · simp [count,eq,mem]
  · have empty (i) : bs i ≠ w := fun h => touched ⟨i,h⟩
    refine ⟨(none,vertical z w),⟨ok,valid,adj,rfl,rfl,Or.inl rfl,?_⟩,?_⟩
    · intro i
      simp [empty i]
    · intro i axis
      by_cases mem : i∈labels
      · simp [count,mem,price]; split <;> simp [toll,empty,zero]
      · simp [count,mem]

theorem charged (run : Path m bs z bt w cv ch a) (ok : Proper m bs z) :
    ∃ l, Charged (rule m labels) (bs,z) l (bt,w) ∧ l.length=a ∧
      ∀ (i : T) (axis : Bool),
         count (some i,axis) l =
         if hi : i∈labels then (if axis then cv else ch) ⟨i,hi⟩ else 0 := by
  generalize en : (m:Int) = n' at run ok
  induction run with
  | stay =>
    exact ⟨[],.root,rfl,by intro i axis; split <;> simp [count,zero]⟩
  | @step s z w valid adj =>
    subst n'
    obtain ⟨c,step,fees⟩ := one_tag ok valid adj
    exact ⟨[c],Charged.snoc .root step,rfl,by intro i axis; cases axis <;> exact fees _ _⟩
  | @join s t u z x y v h v' h' a b l _ ih jh =>
    obtain ⟨wl,pl,ll,cl⟩ := ih ok
    obtain ⟨wr,pr,lr,cr⟩ := jh (preserve l ok)
    refine ⟨_,ChargedGlue pl pr,by simp [ll,lr],?_⟩
    intro i axis
    rw [count_add,cl,cr]
    by_cases mem : i∈labels <;> cases axis <;> simp [mem,plus]

theorem count_le {A : Type} [DecidableEq A] (a : A) (l : List A) : count a l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons _ _ ih =>
    rw [count,List.length_cons]; split <;> omega

theorem chargedFits (run : Path m bs z bt w cv ch a) (ok : Proper m bs z)
    (all : List T) (distinct : Distinct all) (cover : ∀ i, i ∈ all)
    (V H : T → Nat)
    (budget : ∀ i : Sub labels, cv i ≤ V i.val ∧ ch i ≤ H i.val)
    (room : ∀ axis : Bool, a ≤ total ((all.filter (fun i => decide (i∉labels))).map
        (if axis then V else H))) :
    ∃ l, Charged (rule m labels) (bs,z) l (bt,w) ∧ Fits labels (cash V H all) l := by
  obtain ⟨l,run',len,fees⟩ := charged run ok
  refine ⟨l,run',?_⟩
  rintro ⟨i,axis⟩
  cases i with
  | none =>
    rw [free_cash]
    exact Nat.le_trans (count_le _ _) (len ▸ room axis)
  | some i =>
    rw [fees]
    by_cases hit : i∈labels
    · rw [dif_pos hit, tracked_cash all distinct V H labels i axis hit, if_pos (cover i)]
      cases axis
      · exact (budget ⟨i,hit⟩).2
      · exact (budget ⟨i,hit⟩).1
    · simp [hit]

#print axioms chargedFits
end Parking
