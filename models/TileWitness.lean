-- SPDX-License-Identifier: MIT
-- 保留具体右下角盘和具体移动表的结论。短接定理直接以该条移动表为对象。
import TileTurn
namespace TileNet.Frame
open Physical PuzzleLogic
variable {n : Nat} {β : Pos n} {A : Board n} {qs : List (Pos n)} {H : Prop}

structure Witness (β : Pos n) (A : Board n) (w : List (Pos n)) (H : Prop) : Prop where
  corner : Corner β
  legal : Perm A
  blank : A β=β
  solution : (ordinary β).valid A w
  size : 2≤w.length ∧ w.length≤2*(n*n)
  side : BothEnds (turn β) (w.map turn) true
  avoids : sideStep false ∉ (turn β::w.map turn).map emb
  proper : ProperGeodesics β A w
  best : Optimal (ordinary β) A w ↔ ¬ H
  within : Within (ordinary β) A (w.length-2) ↔ H
  exact : Exact (ordinary β) A (w.length-2) ↔ H
  gap : ∀ alt, (ordinary β).valid A alt → alt.length<w.length →
      alt.length+2=w.length ∧ Optimal (ordinary β) A alt ∧
      BothEnds (turn β) (alt.map turn) false ∧ sideStep true ∉ (turn β::alt.map turn).map emb

theorem rotated (home : emb β=corner0) (walk : Walk β A β qs id β)
    (maxLen : qs.length≤2*(n*n)) (ends : BothEnds β qs true)
    (avoid : sideStep false ∉ (β::qs).map emb) (proper : ProperGeodesics β A qs)
    (saves : (∃ q, Walk β A β q id β ∧ q.length<qs.length) ↔ H)
    (clean : ∀ alt, Walk β A β alt id β → alt.length<qs.length →
      alt.length+2=qs.length ∧ BothEnds β alt false ∧ sideStep true ∉ (β::alt).map emb) :
    Witness (turn β) (transform A) (qs.map turn) H := by
  have legal : (physical (turn β)).valid (transform A) (qs.map turn) :=
    turn_solve (β:=β) (A:=A) walk
  have reach : PuzzleLogic.Reach (physical (turn β)) (transform A) := ⟨_,legal⟩
  have blank := closedHole reach
  have ok := (move_iff blank _).mpr legal
  have back : ∀ alt, (ordinary (turn β)).valid (transform A) alt →
      Walk β A β (alt.map turn) id β :=
    fun alt good => turn_restore ((move_iff blank _).mp good)
  have pos : 2≤qs.length := by
    obtain ⟨q,t,_,_,eq,_⟩ := ends
    have even := walk.all_even
    rw [eq,List.length_cons] at even ⊢
    omega
  have low : ∀ alt, (ordinary (turn β)).valid (transform A) alt → qs.length-2 ≤ alt.length := by
    intro alt good
    by_cases lt : alt.length<qs.length
    · have gap := (clean _ (back alt good) (by simpa)).1
      rw [List.length_map] at gap
      omega
    omega
  have win : Within (ordinary (turn β)) (transform A) (qs.length-2) ↔ H := by
    constructor
    · rintro ⟨alt,good,len⟩
      change alt.length≤_ at len
      exact saves.mp ⟨_,back alt good,by rw [List.length_map]; omega⟩
    intro yes
    obtain ⟨alt,good,lt⟩ := saves.mpr yes
    have gap := (clean _ good lt).1
    exact ⟨_,(move_iff blank _).mpr (turn_solve (β:=β) (A:=A) good),by
      change (alt.map turn).length≤_
      rw [List.length_map]
      omega⟩
  refine ⟨turn_corner _ home,closedPerm reach,blank,ok,by rw [List.length_map]; exact ⟨pos,maxLen⟩,
    by rw [turn_twice,turn_list]; exact ends,by rw [turn_twice,turn_list]; exact avoid,
    proper_turn proper,?_,?_,?_,?_⟩
  · constructor
    · intro best sat
      obtain ⟨w,h,lt⟩ := win.mpr sat
      have le := best.2.2 w h
      simp only [ordinary,List.length_map] at lt le
      omega
    intro no
    refine ⟨ok,⟨_,ok,Nat.le_refl _⟩,?_⟩
    intro alt good
    simp only [ordinary,List.length_map]
    exact Nat.le_of_not_lt (fun short => no (saves.mp
      ⟨_,back alt good,by rw [List.length_map]; exact short⟩))
  · rw [List.length_map]
    exact win
  · rw [List.length_map]
    exact ⟨fun exactFee => win.mp exactFee.1,fun yes => ⟨win.mpr yes,low⟩⟩
  intro alt good lt
  rw [List.length_map] at lt ⊢
  obtain ⟨gap,dir,away⟩ := clean _ (back alt good) (by simpa)
  rw [List.length_map] at gap
  rw [turn_twice]
  refine ⟨gap,⟨good,⟨_,good,Nat.le_refl _⟩,?_⟩,dir,away⟩
  intro other legal
  have lo := low _ legal
  change alt.length≤other.length
  omega

#print axioms rotated
end TileNet.Frame
