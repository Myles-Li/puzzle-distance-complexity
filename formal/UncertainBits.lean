-- SPDX-License-Identifier: MIT
-- 在某个选择点对应的行上，两个可能的列向量恰在连续两列取反。
import UncertainPickRow
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

variable {i : I} {v : Int} {l : List I} {k : Nat}

theorem same_two (G : Net I) {j : I}
    (ind : v=G.pin j → x j=y j) (k : Nat) (a : k<2) (s t : List Slot) :
    entry (G.twin x j++s) (bit v) k=entry (G.twin y j++t) (bit v) k := by
  have loc : k=0 ∨ k=1 := by omega
  by_cases m : v=G.pin j
  · have e := ind m
    rcases loc with rfl|rfl <;> cases f : y j <;> simp [twin,e,f,entry]
  rcases loc with rfl|rfl <;> cases f : x j <;> cases g : y j <;>
    simp [twin,f,g,entry,bit,m]

theorem past_two (G : Net I) (x : I → Bool) (j : I) (s : List Slot) (k : Nat) :
    entry (G.twin x j++s) (bit v) (k+2) = entry s (bit v) k := by
  cases e : x j <;> simp only [twin,e,Bool.false_eq_true,if_true,if_false] <;> rfl

theorem addons_match (ind : ∀ j, j∈l → v=G.pin j → x j=y j) (k : Nat) :
    entry (G.addons x l) (bit v) k=entry (G.addons y l) (bit v) k := by
  induction l generalizing k with
  | nil => rfl
  | cons j l ih =>
    rw [addons,addons]
    by_cases a : k<2
    · exact same_two G (ind j (List.mem_cons_self _ _)) k a _ _
    obtain ⟨r,rfl⟩ : ∃ r,k=r+2 := ⟨k-2,by omega⟩
    rw [past_two,past_two]
    exact ih (fun i m => ind i (List.mem_cons_of_mem _ m)) _

theorem entry_prefix {s t : List Slot} (b : List Slot) (f : Slot → Int)
    (a : ∀ k, entry s f k=entry t f k) (k : Nat) :
    entry (b++s) f k=entry (b++t) f k := by
  induction b generalizing k with
  | nil => exact a _
  | cons j b ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _

theorem stable {v : Int} (ind : ∀ j, v=G.pin j → x j=y j) (n : Int) :
    vec n (G.tabs x) v = vec n (G.tabs y) v := by
  funext c
  exact entry_prefix G.core _ (addons_match (fun j _ => ind j)) _

def Flips (s t : List Slot) (v : Int) (c : Nat) :=
  ∀ d, (entry s (bit v) d≠entry t (bit v) d ↔ d=c ∨ d=c+1)

theorem first_pair (h : G.Sound) (i : I) (s t : List Slot)
    (e : ∀ d, entry s (bit (G.pin i)) d=entry t (bit (G.pin i)) d) :
    Flips (G.twin (no I) i++s) (G.twin (yes I) i++t) (G.pin i) 0 := by
  intro d
  have f := h.notPin i i false
  have g := h.notPin i i true
  by_cases z : d<2
  · have m : d=0 ∨ d=1 := by omega
    rcases m with rfl|rfl <;> simp [twin,no,yes,entry,bit,f,g]
  obtain ⟨r,rfl⟩ : ∃ r,d=r+2 := ⟨d-2,by omega⟩
  rw [past_two,past_two,e]
  simp

theorem later_pair (G : Net I) {v : Int} {j : I} {s t : List Slot}
    {c : Nat} (away : v≠G.pin j) (p : Flips s t v c) :
    Flips (G.twin (no I) j++s) (G.twin (yes I) j++t) v (c+2) := by
  intro d
  by_cases z : d<2
  · have e := same_two (x:=no I) (y:=yes I) G (fun q => (away q).elim) d z s t
    rw [e]
    simp; omega
  obtain ⟨r,rfl⟩ : ∃ r,d=r+2 := ⟨d-2,by omega⟩
  rw [past_two,past_two,p]
  omega

theorem prefix_pair {s t : List Slot} {c : Nat} (a : Flips s t v c) (b : List Slot) :
    Flips (b++s) (b++t) v (b.length+c) := by
  induction b with
  | nil => simpa using a
  | cons j b ih =>
    intro d
    rw [List.length_cons]
    cases d with
    | zero =>
      change (bit v j≠bit v j) ↔ _
      simp; omega
    | succ d =>
      change (entry (b++s) (bit v) d≠entry (b++t) (bit v) d) ↔ _
      rw [ih]; omega

theorem where_pair (h : G.Sound) (d : distinct (l.map G.pin)) (m : i∈l) :
    ∃ c, c+1<2*l.length ∧
      Flips (G.addons (no I) l) (G.addons (yes I) l) (G.pin i) c := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.map_cons,distinct] at d
    rw [List.length_cons,addons,addons]
    rcases List.mem_cons.mp m with m|m
    · subst j
      refine ⟨0,by omega,first_pair h i _ _ (addons_match ?_)⟩
      intro u a e
      exact (d.1 (List.mem_map.mpr ⟨u,a,e.symm⟩)).elim
    obtain ⟨c,a,b⟩ := ih d.2 m
    have e : G.pin i≠G.pin j := fun q => d.1 (List.mem_map.mpr ⟨i,m,q⟩)
    exact ⟨c+2,by omega,later_pair G e b⟩

theorem select_column (h : G.Sound) (a : G.light) (i : I) :
    ∃ c : Int, (0≤c ∧ c+1<G.side) ∧ ∀ d : Int, 0≤d → d<G.side →
    (vec G.side (G.tabs (no I)) (G.pin i) d ≠ vec G.side (G.tabs (yes I)) (G.pin i) d ↔
      d=c ∨ d=c+1) := by
  obtain ⟨c,b,f⟩ := where_pair h (distinct_cat.mp h.diff).2.1 (h.all i)
  have m := columns h a
  unfold size at m
  refine ⟨↑(G.core.length+c),⟨by omega,by omega⟩,?_⟩
  intro d lo hi
  have a' := Int.toNat_of_nonneg lo
  rw [vec,vec,Int.emod_eq_of_lt lo hi,tabs,tabs,prefix_pair f G.core]
  omega

#print axioms select_column
end LoopLock.Family.Net

