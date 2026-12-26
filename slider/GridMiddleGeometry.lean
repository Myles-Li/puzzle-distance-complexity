-- SPDX-License-Identifier: MIT
import GridMiddleDetour

/-!
低费用诱导图在至少四维时保持直径。最短编辑距离除一种情况外原样保留，
唯一的例外是原距离二且两个共同邻居都被删去，此时精确增至四。
-/
namespace Grid.Duo.Middle
open Physical PuzzleLogic SwitchCost
variable {q r d : Nat} {u v : Code q d}

theorem edit_parity (f : Statement q (Fin r)) (hd : 1≤d)
    {A B : Board (offer f hd).n} {L k : Nat} (p : Edits (offer f hd) L A B k) :
    ∀ u v, plate f hd u=A → plate f hd v=B → distance u v%2=k%2 := by
  have cube := (output f hd).2.2
  induction p with
  | start _ _ =>
    intro u v a b
    rw [cube.one u v (a.trans b.symm),ham_refl]
  | @next B C k old step _ _ ih =>
    intro u v a b
    obtain ⟨w,e⟩ := cube.onto B old.track.end_ok.1
    have previous := ih u w a e
    rw [←e,←b] at step
    have cost := (adjacent f hd w v).mp step
    obtain ⟨_,eq⟩ := even_triangle u w v
    rw [Valley.commute v u] at eq
    omega

theorem exact_path (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (room : 3≤width q d)
    (first : ¬Failed f hd u) (last : ¬Failed f hd v) :
    ∃ k, CheapEdits f hd u v k ∧
      (∀ j, CheapEdits f hd u v j → k≤j) ∧
      (k=distance u v ∨ (distance u v=2 ∧ k=4)) := by
  by_cases straight : CheapEdits f hd u v (distance u v)
  · exact ⟨_,straight,fun _ p => lower f hd p u v rfl rfl,.inl rfl⟩
  obtain ⟨dist,path⟩ := (low_path f hq hd room first last).resolve_left straight
  refine ⟨4,path,?_,.inr ⟨dist,rfl⟩⟩
  intro j p
  have lo := lower f hd p u v rfl rfl
  have even := edit_parity f hd p u v rfl rfl
  have ne : j≠distance u v := fun e => straight (e ▸ p)
  omega

theorem geometry (f : Statement q (Fin r)) (hq : 1≤q) (hd : 1≤d) (room : 3≤width q d) :
    let o := offer f hd
    (∀ A B, o.fill A → o.fill B → Exact o.rule A o.K → Exact o.rule B o.K →
      ∃ t k, Number (fun i => A i≠B i) (3*t) ∧ k≤width q d ∧ Edits o o.K A B k ∧
        (∀ j, Edits o o.K A B j → k≤j) ∧ (k=t ∨ (t=2 ∧ k=4))) ∧
    Edits o o.K o.left o.right (width q d) ∧
    ∀ L j, Edits o L o.left o.right j → width q d≤j := by
  intro o
  refine ⟨?_,?_,?_⟩
  · intro A B a b lowA lowB
    obtain ⟨x,rfl⟩ := (output f hd).2.2.onto A a
    obtain ⟨y,rfl⟩ := (output f hd).2.2.onto B b
    obtain ⟨k,p,min,spec⟩ := exact_path f hq hd room
      ((price f hq hd x).1.mp lowA) ((price f hq hd y).1.mp lowB)
    refine ⟨_,k,printed f hd x y,?_,p,min,spec⟩
    have hi := ham_upper x y
    unfold width at *
    omega
  · have low (b : Bool) : ¬Failed f hd (fun _ => b) :=
      fun h => (no_witness f hd _).mp h ⟨_,end_free f hq hd b⟩
    have gap : distance (zeros (width q d)) (ones _)=width q d := opposite _
    have edge := long_path f hq hd (low false) (low true) (gap.symm ▸ room)
    change CheapEdits f hd (zeros _) (ones _) (distance (zeros (width q d)) (ones _)) at edge
    rw [gap] at edge
    exact (endpoints f hd).1.symm ▸ (endpoints f hd).2.symm ▸ edge
  intro L k p
  have gap := lower f hd p _ _ (endpoints f hd).1.symm (endpoints f hd).2.symm
  rw [opposite] at gap
  exact gap

#print axioms edit_parity
#print axioms exact_path
#print axioms geometry

end Grid.Duo.Middle
