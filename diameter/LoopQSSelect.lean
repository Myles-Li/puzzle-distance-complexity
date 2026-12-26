-- SPDX-License-Identifier: MIT
-- 任意行只受同名选择位控制，且每个选择行的两种读法恰好在一个坐标分歧。
import LoopQSBase
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool} {n : Int}
variable {v : Int} {l : List I}

theorem lamp_match (G : Net I) {i : I} (ind : v=G.pin i → x i=y i) :
    G.signedLamp x i v=G.signedLamp y i v := by
  by_cases m : v=G.pin i
  · simp [signedLamp,headL,headR,ind m]
  cases e : x i <;> cases f : y i <;>
    simp [signedLamp,headL,headR,e,f,bit,m]

theorem signed_add_match (ind : ∀ j, j∈l → v=G.pin j → x j=y j) (k : Nat) :
    signalAt (G.signedAdd x l) k v=signalAt (G.signedAdd y l) k v := by
  induction l generalizing k with
  | nil => rfl
  | cons i l ih =>
    cases k with
    | zero => exact lamp_match G (ind i (List.mem_cons_self _ _))
    | succ k =>
      cases k with
      | zero => rfl
      | succ k => exact ih (fun j m => ind j (List.mem_cons_of_mem _ m)) k

theorem signed_prefix_match {s t : List Signal} (b : List Signal)
    (a : ∀ k, signalAt s k v=signalAt t k v) (k : Nat) :
    signalAt (b++s) k v=signalAt (b++t) k v := by
  induction b generalizing k with
  | nil => exact a k
  | cons j b ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem signed_stable (ind : ∀ j, v=G.pin j → x j=y j) (n : Int) :
    G.signedVec x n v=G.signedVec y n v := by
  funext c
  exact signed_prefix_match (G.core.map lamp) (signed_add_match (fun j _ => ind j)) _

def Change (s t : List Signal) (v : Int) (k : Nat) :=
  signalAt s k v=1 ∧ signalAt t k v= -1 ∧
    ∀ d, signalAt s d v≠signalAt t d v ↔ d=k

theorem prefix_change {s t : List Signal} {k : Nat} (b : List Signal) (a : Change s t v k) :
    Change (b++s) (b++t) v (b.length+k) := by
  induction b with
  | nil => simpa using a
  | cons j b ih =>
    rw [List.length_cons,Nat.succ_add]
    refine ⟨ih.1,ih.2.1,?_⟩
    intro d
    cases d with
    | zero => simp [signalAt]
    | succ d => simp [signalAt,ih.2.2]

theorem signed_first (h : G.Sound) (i : I) (s t : List Signal)
    (e : ∀ d, signalAt s d (G.pin i)=signalAt t d (G.pin i)) :
    Change (G.signedLamp (no I) i::zeroVec::s)
      (G.signedLamp (yes I) i::zeroVec::t) (G.pin i) 0 := by
  have f := h.notPin i i false
  have g := h.notPin i i true
  have p : G.signedLamp (no I) i (G.pin i)=1 := by
    simp [signedLamp,headL,headR,no,bit,g]
  have q : G.signedLamp (yes I) i (G.pin i)= -1 := by
    simp [signedLamp,headL,headR,yes,bit,f]
  refine ⟨p,q,?_⟩
  intro d
  cases d with
  | zero => simp [signalAt,p,q]
  | succ d => cases d <;> simp [signalAt,e]

theorem signed_later (G : Net I) {s t : List Signal} {j : I} {k : Nat}
    (away : v≠G.pin j) (a : Change s t v k) :
    Change (G.signedLamp (no I) j::zeroVec::s)
      (G.signedLamp (yes I) j::zeroVec::t) v (k+2) := by
  refine ⟨a.1,a.2.1,?_⟩
  intro d
  cases d with
  | zero =>
    have e := lamp_match (x:=no I) (y:=yes I) G (fun q => (away q).elim)
    simp [signalAt,e]
  | succ d =>
    cases d with
    | zero => simp [signalAt]
    | succ d => simp [signalAt,a.2.2]

theorem signed_locate (h : G.Sound) {i : I} (d : distinct (l.map G.pin)) (m : i∈l) :
    ∃ k, k<2*l.length ∧
      Change (G.signedAdd (no I) l) (G.signedAdd (yes I) l) (G.pin i) k := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [List.map_cons,distinct] at d
    rw [List.length_cons,signedAdd,signedAdd]
    rcases List.mem_cons.mp m with m|m
    · subst j
      refine ⟨0,by omega,signed_first h i _ _ (signed_add_match ?_)⟩
      intro u a e
      exact (d.1 (List.mem_map.mpr ⟨u,a,e.symm⟩)).elim
    obtain ⟨k,a,b⟩ := ih d.2 m
    have e : G.pin i≠G.pin j := fun q => d.1 (List.mem_map.mpr ⟨i,m,q⟩)
    exact ⟨k+2,by omega,signed_later G e b⟩

theorem signed_select (h : G.Sound) (i : I) (ge : (G.size : Int)≤n) :
    ∃ c : Int, (0≤c ∧ c<(G.size : Int)) ∧
      G.signedVec (no I) n (G.pin i) c=1 ∧ G.signedVec (yes I) n (G.pin i) c= -1 ∧
      ∀ d : Int, 0≤d → d<n →
      (G.signedVec (no I) n (G.pin i) d≠G.signedVec (yes I) n (G.pin i) d ↔ d=c) := by
  obtain ⟨k,b,f⟩ := signed_locate h (distinct_cat.mp h.diff).2.1 (h.all i)
  have a := prefix_change (G.core.map lamp) f
  rw [List.length_map] at a
  let c : Int := ↑(G.core.length+k)
  have lo : 0≤c := by dsimp only [c]; omega
  have hi : c<(G.size : Int) := by dsimp only [c,size]; omega
  have e : (c%n).toNat=G.core.length+k := by
    rw [Int.emod_eq_of_lt lo (by omega)]
    rfl
  refine ⟨c,⟨lo,hi⟩,?_,?_,?_⟩
  · rw [signedVec,e]; exact a.1
  · rw [signedVec,e]; exact a.2.1
  intro d u v
  have p := Int.toNat_of_nonneg u
  rw [signedVec,signedVec,Int.emod_eq_of_lt u v,signedCols,signedCols,a.2.2]
  dsimp only [c]
  omega

end LoopLock.Family.Net
#print axioms LoopLock.Family.Net.signed_stable
#print axioms LoopLock.Family.Net.signed_select

