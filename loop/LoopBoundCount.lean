-- 计数所有长度不超过阈值的普通单位步词。没有解时给出基数为零的证明。
import LoopPinned
namespace LoopLock.Counting
open LoopLock.Compare LoopLock.Sharp LoopLock.Normal

variable {vs xs ys pi : List Int} {es : List Slot} {p q a b n : Int} {m cap : Nat}

theorem order_rev : HamiltonOrder vs es pi.reverse ↔ HamiltonOrder vs es pi := by
  simp only [HamiltonOrder,rev_order_iff,rev_path_iff]

theorem two_directions (d : Ends vs es a b p q) (t : Counts (Between vs es a b) m) :
    Counts (HamiltonOrder (p::q::vs) (aug es a b p q)) (m+m) := by
  have f := t.image (pin p q) (fun _ _ _ _ => pin_inj)
  have r := t.image (fun xs => (pin p q xs).reverse) (fun i j _ _ e => by
    have z := congrArg List.reverse e
    rw [List.reverse_reverse,List.reverse_reverse] at z
    exact pin_inj z)
  apply (f.add r ?_).replace
  · intro pi
    constructor
    · rintro (⟨xs,h,rfl⟩|⟨xs,h,rfl⟩)
      · exact (pinned_iff d).mpr h
      · exact order_rev.mpr ((pinned_iff d).mpr h)
    · intro h
      rcases oriented d h.1 h.2 with ⟨xs,e⟩|⟨xs,e⟩
      · exact Or.inl ⟨xs,(pinned_iff d).mp (e ▸ h),e⟩
      · have k := order_rev.mpr h
        rw [e] at k
        exact Or.inr ⟨xs,(pinned_iff d).mp k,by simp only [←e,List.reverse_reverse]⟩
  · rintro _ ⟨xs,_,rfl⟩ ⟨ys,_,e⟩
    simp only [pin_rev] at e
    exact d.apart (List.cons.inj e).1

def Short (n : Int) (P : Board) (k : Int) (w : Word) : Prop :=
  Legal n w ∧ Solves n P w ∧ (w.length : Int)≤k

theorem threshold_of_hamilton (g : Graph vs es cap) (h : side vs cap≤n)
    (len : 2≤vs.length) (ok : Hamiltonian vs es) :
    ∀ w, Optimal n (graphBoard n vs es cap) w ↔
      Short n (graphBoard n vs es cap) (charge vs.length cap 1) w := by
  have z := (pc_hamilton g.points (by omega)).mpr ok
  intro w
  constructor
  · intro t
    exact ⟨t.1,t.2.1,by rw [optimal_charge g h t,z]; exact Int.le_refl _⟩
  · rintro ⟨l,s,b⟩
    refine ⟨l,s,?_⟩
    intro v u t
    have k := graph_lower g h u t
    rw [z] at k
    omega

theorem threshold_count (g : Graph vs es cap) (h : side vs cap≤n) (len : 2≤vs.length)
    (pr : Private vs es cap) (t : Counts (HamiltonOrder vs es) m) :
    Counts (Short n (graphBoard n vs es cap) (charge vs.length cap 1))
      (m*multiplier vs.length cap 1) := by
  by_cases ok : Hamiltonian vs es
  · have z := (pc_hamilton g.points (by omega)).mpr ok
    have b : Counts (Best vs es) m := by
      apply t.replace
      intro pi
      simp only [Best,HamiltonOrder,z,pieces_one]
    have s := solution_count g h len pr b
    rw [z] at s
    exact s.replace (threshold_of_hamilton g h len ok)
  · have none : Counts (HamiltonOrder vs es) 0 :=
      Counts.empty _ (fun i v => ok ⟨i,v⟩)
    rw [t.unique none,Nat.zero_mul]
    apply Counts.empty
    intro w u
    have br := graph_lower g h u.1 u.2.1
    have bound := u.2.2
    have ne : pc vs es≠1 := fun e => ok ((pc_hamilton g.points (by omega)).mp e)
    obtain ⟨pi,o,e⟩ := pc_order g.points es
    have j := pieces_pos (pi:=pi) (by rw [o.len g.points]; omega) es
    unfold charge at br bound
    omega

theorem between_count (d : Ends vs es a b p q) (t : Counts (Between vs es a b) m)
    (h : side (p::q::vs) 4 ≤ n) :
    Counts (Short n (graphBoard n (p::q::vs) (aug es a b p q) 4) (10*((vs.length:Int)+2)+2))
      ((m+m)*multiplier (vs.length+2) 4 1) := by
  have z := threshold_count d.board h (by simp) d.slots (two_directions d t)
  rw [show charge (p::q::vs).length 4 1=10*((vs.length:Int)+2)+2 by
    simp [charge]; omega] at z
  exact z

theorem between_solution (d : Ends vs es a b p q) (witness : Between vs es a b xs)
    (h : side (p::q::vs) 4 ≤ n) :
    Optimal n (graphBoard n (p::q::vs) (aug es a b p q) 4)
      (undo (graphWord n (p::q::vs) (aug es a b p q) 4 (pin p q xs))) := by
  have t := (pinned_iff d).mpr witness
  have u := h
  apply (threshold_of_hamilton d.board u (by simp) ⟨_,t⟩ _).mpr
  obtain ⟨l,s,b⟩ := graph_solve d.board u t.1
  rw [(pieces_one _ _).mpr t.2] at b
  exact ⟨l,s,by omega⟩

#print axioms threshold_count
#print axioms between_count
#print axioms between_solution
end LoopLock.Counting
