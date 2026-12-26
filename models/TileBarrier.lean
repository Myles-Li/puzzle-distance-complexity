-- SPDX-License-Identifier: MIT
-- 若给定解可以缩短，任何从给定解内部到更优解内部的过渡都须让空格回到目标角。
import TileSeparation
namespace TileNet.Separation
open TileCharge Physical PuzzleLogic
variable {n : Nat} {β p q t : Pos n} {A B C : Board n} {w u : List (Pos n)} {i : Bool}

theorem flag_at (c : Corner β) (avoid : avoids β w (!i)) (block : Blocks β A w i)
    (inside : Mid β A w B p) (loc : atSide i t) :
    B β=A t := by
  have off := no_return c avoid block inside
  obtain ⟨s,v,_,_,rfl,left,_⟩ := inside
  have eq := conserved c loc left (left_avoids avoid)
  simpa only [flag,if_pos rfl,if_neg off] using eq.symm

theorem selected (h : BothEnds (turn β) (w.map turn) i) :
    ∃ t : Pos n, atSide i t := by
  obtain ⟨r,_,_,e,_⟩ := h
  exact ⟨turn r,by rw [atSide,turn_twice,e]⟩

theorem md_next {a b : Cell} (e : Adj a b) (x : Cell) : MD a x≤1+MD b x := by
  unfold Adj at e
  unfold MD
  omega

theorem md_bound (h : Walk β A p u B q) : MD (emb p) (emb q) ≤ u.length := by
  induction h with
  | stop => simp [MD]
  | @step _ _ _ _ r _ _ e _ ih =>
    have le := md_next e (emb r)
    rw [List.length_cons]
    omega

theorem via (h : Walk β A p u B q) (z : Pos n) (mem : z∈p::u) :
    MD (emb p) (emb z)+MD (emb z) (emb q) ≤ u.length := by
  induction h with
  | stop =>
    simp at mem
    subst z
    simp [MD]
  | @step _ _ _ _ r _ _ e tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst z
      have le := md_bound tail
      have adj := md_next e (emb r)
      rw [List.length_cons]
      have self (x : Cell) : MD x x=0 := by simp [MD]
      rw [self]
      omega
    have le := ih later
    have adj := md_next e (emb z)
    rw [List.length_cons]
    omega

theorem nonzero (ne : p≠q) : 1≤MD (emb p) (emb q) := by
  apply Nat.le_of_not_lt
  intro lt
  unfold MD at lt
  apply ne
  apply emb_inj
  exact Prod.ext (by omega) (by omega)

def Barrier (β : Pos n) (B : Board n) (p : Pos n) (C : Board n) (q : Pos n) :=
  B β≠C β ∧ p≠β ∧ q≠β ∧
  ∀ path, Walk β B p path C q →
    β∈p::path ∧ 2≤path.length ∧
    MD (emb p) (emb β)+MD (emb β) (emb q)≤path.length

theorem barrier {H : Prop} (cert : Frame.Witness β A w H)
    (good : (ordinary β).valid A u) (short : u.length<w.length)
    (left : Mid β A w B p) (right : Mid β A u C q) : Barrier β B p C q := by
  obtain ⟨_,opt,ends,away⟩ := cert.gap u good short
  have no : Blocks β A w true := fun v ok lt =>
    no_visit (cert.gap v ⟨β,ok⟩ lt).2.2.2
  have no' : Blocks β A u false := fun v ok lt =>
    False.elim (Nat.not_lt_of_le (opt.2.2 v ⟨β,ok⟩) lt)
  have side : avoids β w (!true) := no_visit cert.avoids
  have other : avoids β u (!false) := no_visit away
  obtain ⟨x,hx⟩ := selected cert.side
  obtain ⟨y,hy⟩ := selected ends
  have l := flag_at cert.corner side no left hx
  have r := flag_at cert.corner other no' right hy
  have diff : B β ≠ C β := by
    rw [l,r]
    intro eq
    have same := cert.legal.1 x y eq
    subst y
    have bad := hx.symm.trans hy
    contradiction
  have lo := no_return cert.corner side no left
  have hi := no_return cert.corner other no' right
  refine ⟨diff,lo,hi,?_⟩
  intro path walk
  have hit := walk.changed (Ne.symm diff)
  have charge := via walk β hit
  exact ⟨hit,Nat.le_trans (Nat.add_le_add (nonzero lo) (nonzero (Ne.symm hi))) charge,charge⟩

#print axioms via
#print axioms barrier
end TileNet.Separation
