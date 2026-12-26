-- SPDX-License-Identifier: MIT
-- 同时半转坐标与标签。任意分割与候选短接都能转回，所以所有真连续子路的最优性仍成立。
import TilePromise
import HammingRotate
namespace TileNet.Frame
open Physical PuzzleLogic
variable {n : Nat} {β : Pos n} {A : Board n} {w : List (Pos n)} {H : Prop}

theorem turn_list (qs : List (Pos n)) : (qs.map turn).map turn=qs := by
  rw [List.map_map,show turn ∘ (@turn n)=id by funext i; exact turn_twice i,List.map_id]

theorem proper_turn (h : ProperGeodesics β A w) :
    ProperGeodesics (turn β) (transform A) (w.map turn) := by
  intro x y C D pre mid post split head inside tail short other walk
  have left := turn_walk head
  have body := turn_walk inside
  have right := turn_walk tail
  have alt := turn_walk walk
  have eq := congrArg (List.map turn) split
  simp only [turn_twice,transform_back,transform_goal] at left body right alt
  rw [turn_list,List.map_append,List.map_append] at eq
  have fee := h _ _ _ _ _ _ _ eq left body right (by simpa using short) _ alt
  simpa using fee

def StandardPromise (β : Pos n) (A : Board n) (H : Prop) :=
  Corner β ∧ Perm A ∧ A β=β ∧
  ∃ qs, (ordinary β).valid A qs ∧ 2≤qs.length ∧
    BothEnds (turn β) (qs.map turn) true ∧ ProperGeodesics β A qs ∧
    (Optimal (ordinary β) A qs ↔ ¬ H) ∧
    (Within (ordinary β) A (qs.length-2) ↔ H) ∧
    (Exact (ordinary β) A (qs.length-2) ↔ H) ∧
    ∀ alt, (ordinary β).valid A alt → alt.length<qs.length →
      alt.length+2=qs.length ∧ Optimal (ordinary β) A alt ∧
      BothEnds (turn β) (alt.map turn) false ∧ sideStep true ∉ (turn β::alt.map turn).map emb

theorem Promise.standard (h : Promise β A H) (home : emb β=corner0) :
    StandardPromise (turn β) (transform A) H := by
  obtain ⟨qs,walk,ends,proper,opt,save,clean⟩ := h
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
      have lo := low alt good
      exact save.mp ⟨_,back alt good,by rw [List.length_map]; omega⟩
    intro yes
    obtain ⟨alt,good,gap⟩ := save.mpr yes
    exact ⟨_,(move_iff blank _).mpr (turn_solve (β:=β) (A:=A) good),by
      change (alt.map turn).length≤_
      rw [List.length_map]
      omega⟩
  refine ⟨turn_corner _ home,closedPerm reach,blank,qs.map turn,ok,by simpa,
    by rw [turn_twice,turn_list]; exact ends,proper_turn proper,?_,?_,?_,?_⟩
  · constructor
    · intro best
      apply opt.mp
      refine ⟨walk,?_⟩
      intro alt good
      have le := best.2.2 _ ((move_iff blank _).mpr (turn_solve (β:=β) (A:=A) good))
      simpa only [ordinary,List.length_map] using le
    intro no
    refine ⟨ok,⟨_,ok,Nat.le_refl _⟩,?_⟩
    intro alt good
    have le := (opt.mpr no).2 _ (back alt good)
    simpa only [ordinary,List.length_map] using le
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

#print axioms proper_turn
#print axioms Promise.standard
end TileNet.Frame
