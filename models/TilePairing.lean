-- SPDX-License-Identifier: MIT
-- 解轨迹的任意时间对齐。一次配对可消耗两边各一个时刻，也可仅前进一边。
-- 暂停的一边额外放宽为可选该解上任意时刻；同一空格位置出现多次也可任选状态。
import TileHeat
namespace TileNet.Separation
open Physical PuzzleLogic TileCharge
variable {n : Nat} {β p q z : Pos n} {A B C : Board n} {w u : List (Pos n)}

inductive Pairing (β : Pos n) (A : Board n) (w u : List (Pos n)) :
    List (Pos n) → List (Pos n) → Nat → Prop where
  | done : Pairing β A w u [] [] 0
  | both {p q B C x ys zs k}
      (a : At β A w B p) (b : At β A u C q) (bridge : Walk β B p x C q)
      (rest : Pairing β A w u ys zs k) :
      Pairing β A w u (p::ys) (q::zs) (x.length+k)
  | left {p q B C x ys zs k}
      (a : At β A w B p) (b : At β A u C q) (bridge : Walk β B p x C q)
      (rest : Pairing β A w u ys zs k) :
      Pairing β A w u (p::ys) zs (x.length+k)
  | right {p q B C x ys zs k}
      (a : At β A w B p) (b : At β A u C q) (bridge : Walk β B p x C q)
      (rest : Pairing β A w u ys zs k) :
      Pairing β A w u ys (q::zs) (x.length+k)

def Alignment (β : Pos n) (A : Board n) (w u : List (Pos n)) (k : Nat) :=
  Pairing β A w u (β::w) (β::u) k

theorem generate (l : Walk β A β w id β) (r : Walk β A β u id β)
    (ys zs : List (Pos n)) (sub : ∀ p, p∈ys → p∈β::w) (other : ∀ q, q∈zs → q∈β::u) :
    ∃ k, Pairing β A w u ys zs k := by
  have beginL : At β A w A β := ⟨[],_,rfl,.stop (walkStarts l),l⟩
  have beginR : At β A u A β := ⟨[],_,rfl,.stop (walkStarts r),r⟩
  induction ys with
  | nil =>
    induction zs with
    | nil => exact ⟨_,.done⟩
    | cons q zs ih =>
      obtain ⟨k,t⟩ := ih (fun p h => other p (List.mem_cons_of_mem _ h))
      obtain ⟨s,v,C,eq,f,g⟩ := split_visit r (other q (by simp))
      exact ⟨_,.right beginL ⟨s,v,eq,f,g⟩ f t⟩
  | cons p ys ih =>
    obtain ⟨k,t⟩ := ih (fun q h => sub q (List.mem_cons_of_mem _ h))
    obtain ⟨s,v,B,eq,f,g⟩ := split_visit l (sub p (by simp))
    obtain ⟨x,back,_⟩ := f.reverse
    exact ⟨_,.left ⟨s,v,eq,f,g⟩ beginR back t⟩

theorem alignment_exists (l : Walk β A β w id β) (r : Walk β A β u id β) :
    ∃ k, Alignment β A w u k := generate l r _ _ (fun _ h => h) (fun _ h => h)

theorem sum_bound {H : Prop} (cert : Frame.Witness β A w H)
    (good : (ordinary β).valid A u) (short : u.length<w.length)
    {ys zs k} (t : Pairing β A w u ys zs k) : heat β ys+heat β zs≤k := by
  have fee {p q B C x} (a : At β A w B p) (b : At β A u C q)
      (e : Walk β B p x C q) : radius β p+radius β q≤x.length := by
    have bound := (all_crossings cert good short a b x e).2
    unfold radius MD
    unfold MD at bound
    omega
  induction t with
  | done => exact Nat.le_refl _
  | both a b e _ ih | left a b e _ ih | right a b e _ ih =>
    have step := fee a b e
    simp only [heat]
    omega

theorem accumulated {H : Prop} (cert : Frame.Witness β A w H)
    (wrong : A z≠z) (good : (ordinary β).valid A u) (short : u.length<w.length)
    {k} (t : Alignment β A w u k) :
    2*(radius β z*radius β z)≤k := by
  have l := heat_closed ((move_iff cert.blank _).mp cert.solution) wrong
  have r := heat_closed ((move_iff cert.blank _).mp good) wrong
  have sum := sum_bound cert good short t
  omega

#print axioms alignment_exists
#print axioms accumulated
end TileNet.Separation

