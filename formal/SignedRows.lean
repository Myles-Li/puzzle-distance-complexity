-- SPDX-License-Identifier: MIT
-- 保证奇数边长，并让每条行带的左右两侧互不干扰。
import SignedWalk
import LoopQSigned
namespace LoopLock

def bands (b : Nat) : Nat → List Int
  | 0 => []
  | k+1 => (6*(b : Int)) :: bands (b+1) k

theorem bands_size (b k : Nat) : (bands b k).length=k := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [bands,ih]

theorem bands_mem {b k : Nat} {r : Int} :
    r ∈ bands b k ↔ ∃ j : Nat, b ≤ j ∧ j < b+k ∧ r=6*(j : Int) := by
  induction k generalizing b with
  | zero => simp [bands]; omega
  | succ k ih =>
    rw [bands,List.mem_cons,ih]
    constructor
    · rintro (h|⟨j,hl,hu,e⟩)
      · exact ⟨b,by omega,by omega,h⟩
      · exact ⟨j,by omega,by omega,e⟩
    · rintro ⟨j,hl,hu,e⟩
      by_cases eq : j=b
      · left; omega
      · exact Or.inr ⟨j,by omega,by omega,e⟩

theorem bands_diff (b k : Nat) : distinct (bands b k) := by
  induction k generalizing b with
  | zero => exact True.intro
  | succ k ih =>
    rw [bands,distinct]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨j,hl,_,e⟩ := bands_mem.mp h
    omega

theorem bands_split (b k l : Nat) :
    bands b (k+l) = bands b k ++ bands (b+k) l := by
  induction k generalizing b with
  | zero => simp [bands]
  | succ k ih =>
    rw [Nat.succ_add,bands,bands,ih]
    rw [show b+1+k=b+(k+1) by omega]
    rfl

def crew (b cap : Nat) : List Int → Int → Int
  | [] => fun _ => 0
  | v::vs => fun r => if r ∈ bands b cap then v else crew (b+cap) cap vs r

theorem band_bundle (b cap : Nat) (vs : List Int) :
    Bundle cap (crew b cap vs) vs (bands b (vs.length*cap)) := by
  induction vs generalizing b with
  | nil => simp [bands]; exact .nil
  | cons v vs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,bands_split]
    apply Bundle.cons (bands_size _ _)
    · intro r hr
      simp [crew,hr]
    · apply (ih (b+cap)).substOwn
      intro r hr
      have ne : r ∉ bands b cap := by
        have d := bands_diff b (cap+vs.length*cap)
        rw [bands_split,distinct_cat] at d
        exact fun h => d.2.2 _ h hr
      simp [crew,ne]

namespace Family.Net
variable {I : Type} {G : Net I}

theorem bands_layout (G : Net I) (x : I → Bool)
    {n : Int} {k : Nat} (hn : 6*(k : Int)+1 ≤ n) (own : Int → Int) :
    Signed n 2 (bands 0 k) (indices G.size) (fun r => G.signedVec x n (own r)) := by
  refine ⟨by decide,?_,fun _ _ => G.signed_bound _ _ _,?_,?_⟩
  · intro r hr
    obtain ⟨j,_,h,e⟩ := bands_mem.mp hr
    omega
  · intro r _ c ha
    exact G.signed_off x (by omega) (own r) c ha
  · intro r s hr hs ne e hl hu eq
    obtain ⟨i,_,hi,ri⟩ := bands_mem.mp hr
    obtain ⟨j,_,hj,sj⟩ := bands_mem.mp hs
    have t := mod_small eq (by omega) (by omega)
    omega

theorem bv (G : Net I) (x : I → Bool) (n v : Int) :
    Ternary.ternary (G.signedVec x n v) := by
  intro c
  have := G.signed_bound x n v c
  omega

end Family.Net
end LoopLock

