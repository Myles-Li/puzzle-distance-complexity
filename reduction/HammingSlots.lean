-- SPDX-License-Identifier: MIT
import HammingWitness

/-! 每个开关恰给出三个活动格，且任意两个不同开关的四格块自动不相交。
    这里没有额外假设开关位置互不重叠。 -/
namespace PuzzleLogic
open SwitchCost
variable {V : Type} {s m : Nat} {d : Bits s → V → V}

theorem Gates.bd (g : Gates d) (i : Fin s) : g.B i≠g.D i := by
  intro e
  have h := congrArg (d (ones s)) e
  rw [g.b',g.d] at h
  exact g.ab i h

theorem Gates.cd (g : Gates d) (i : Fin s) : g.C i≠g.D i := by
  intro e
  have h := congrArg (d (ones s)) e
  rw [g.c,g.d] at h
  exact g.bc i h.symm

def Gates.slot (g : Gates d) (i : Fin s) : Option Bool → V
  | none => g.A i
  | some false => g.B i
  | some true => g.C i

theorem Gates.mode (g : Gates d) (i : Fin s) (u : Option Bool) (x y : Bits s) :
    d x (g.slot i u)=d y (g.slot i u) ↔ x i=y i := by
  cases u with
  | none =>
    cases e : x i <;> cases f : y i <;> simp [Gates.slot,g.a,e,f,g.diff i,Ne.symm (g.diff i)]
  | some b =>
    cases b <;> cases e : x i <;> cases f : y i <;>
      simp [Gates.slot,g.b',g.c,e,f,g.ac i,Ne.symm (g.ac i),g.cd i,Ne.symm (g.cd i)]

theorem Gates.slot_one (g : Gates d) (i j : Fin s) (u v : Option Bool)
    (e : g.slot i u=g.slot j v) : i=j ∧ u=v := by
  have eq : i=j := by
    apply Classical.byContradiction
    intro ne
    let y : Bits s := fun k => decide (k=i)
    have h : d (zeros s) (g.slot j v)=d y (g.slot j v) :=
      (g.mode _ _ _ _).mpr (by simp [zeros,y,Ne.symm ne])
    rw [←e] at h
    have := (g.mode _ _ _ _).mp h
    simp [zeros,y] at this
  subst j
  refine ⟨rfl,?_⟩
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v => cases v <;> simp [Gates.slot,g.ab i,g.ac i] at e
  | some u =>
    cases v with
    | none => cases u <;> simp [Gates.slot,Ne.symm (g.ab i),Ne.symm (g.ac i)] at e
    | some v =>
      cases u <;> cases v <;> simp [Gates.slot,g.bc i,Ne.symm (g.bc i)] at e ⊢

theorem Gates.slot_static (g : Gates d) (i j : Fin s) (u : Option Bool) :
    g.slot i u ≠ g.D j := by
  intro e
  have h : d (zeros s) (g.slot i u)=d (ones s) (g.slot i u) := by rw [e,g.d,g.d]
  have := (g.mode _ _ _ _).mp h
  contradiction

theorem Gates.d_one (g : Gates d) (i j : Fin s) (e : g.D i=g.D j) : i=j := by
  have h := congrArg (d (zeros s)) e
  rw [g.d,g.d] at h
  exact (g.slot_one i j (some false) (some false) h).1

theorem Gates.moved (g : Gates d) (p : V) (x y : Bits s) :
    d x p≠d y p ↔ ∃ i u, p=g.slot i u ∧ x i≠y i := by
  constructor
  · intro ne
    by_cases pos : ∃ i, p=g.A i ∨ p=g.B i ∨ p=g.C i
    · obtain ⟨i,z⟩ := pos
      have placed : ∃ u, p=g.slot i u := by
        rcases z with a | b | c
        · exact ⟨none,a⟩
        · exact ⟨some false,b⟩
        exact ⟨some true,c⟩
      obtain ⟨u,rfl⟩ := placed
      exact ⟨i,u,rfl,fun h => ne ((g.mode _ _ _ _).mpr h)⟩
    exact False.elim (ne (g.static p (fun i =>
      ⟨fun e => pos ⟨i,.inl e⟩,fun e => pos ⟨i,.inr (.inl e)⟩,
        fun e => pos ⟨i,.inr (.inr e)⟩⟩) x y))
  rintro ⟨i,u,rfl,ne⟩ h
  exact ne ((g.mode _ _ _ _).mp h)

theorem Gates.moved_free {b : Bits (s+m) → V → V} (g : Gates b)
    (t : Bits m) (p : V) :
    b (cat (zeros s) t) p ≠ b (cat (ones s) t) p ↔
      ∃ i : Fin s, ∃ u, p=g.slot (leftIdx m i) u := by
  rw [g.moved]
  constructor
  · rintro ⟨i,u,e,ne⟩
    rcases parts s m i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨j,u,e⟩
    simp at ne
  rintro ⟨i,u,e⟩
  exact ⟨_,u,e,by simp [zeros,ones]⟩

def Slots (s : Nat) : List (Fin s × Option Bool) :=
  (indices s).bind (fun i => [(i,none),(i,some false),(i,some true)])

theorem slots_list (s : Nat) : Lists (fun _ => True) (Slots s) := by
  constructor
  · have byRows (l : List (Fin s)) (h : Simple l) :
        Simple (l.bind (fun i => [(i,none),(i,some false),(i,some true)])) := by
      induction l with
      | nil => exact True.intro
      | cons i l ih =>
        rw [Simple] at h
        apply Simple.join (by simp [Simple]) (ih h.2)
        intro x here there
        obtain ⟨j,lj,z⟩ := (inBind _ _ _).mp there
        have x1 : x.1=i := by
          simp at here
          rcases here with rfl | rfl | rfl <;> rfl
        have x2 : x.1=j := by
          simp at z
          rcases z with rfl | rfl | rfl <;> rfl
        exact h.1 (x1 ▸ x2 ▸ lj)
    apply byRows
    clear byRows
    induction s with
    | zero => trivial
    | succ s ih =>
      rw [indices,Simple]
      refine ⟨?_,ih.map Fin.succ (fun i j e => Fin.succ_inj.mp e)⟩
      intro h
      obtain ⟨i,_,e⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero i e
  intro x
  refine ⟨fun _ => trivial,fun _ => ?_⟩
  rcases x with ⟨i,v⟩
  rw [Slots,inBind]
  refine ⟨i,in_indices _,?_⟩
  cases v with
  | none => simp
  | some t => cases t <;> simp

theorem slots_length (s : Nat) : (Slots s).length=3*s := by
  rw [Slots,bindSize (indices s) (fun i => [(i,none),(i,some false),(i,some true)]) 3 (fun _ => rfl),indices_length,Nat.mul_comm]

theorem Gates.size {b : Bits (s+m) → V → V} (g : Gates b) (t : Bits m) :
    Number (fun p => b (cat (zeros s) t) p ≠ b (cat (ones s) t) p) (3*s) := by
  let key := fun x : Fin s × Option Bool => g.slot (leftIdx m x.1) x.2
  refine ⟨(Slots s).map key,⟨(slots_list s).1.map _ ?_,?_⟩,by simp [slots_length]⟩
  · rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨a,f⟩ := g.slot_one (leftIdx m i) (leftIdx m j) u v e
    have eq : i=j := Fin.ext (congrArg (@Fin.val (s+m)) a)
    rw [eq,f]
  intro p
  dsimp only
  rw [g.moved_free,List.mem_map]
  constructor
  · rintro ⟨⟨i,u⟩,_,e⟩
    exact ⟨i,u,e.symm⟩
  rintro ⟨i,u,e⟩
  exact ⟨(i,u),((slots_list s).2 _).mpr trivial,e.symm⟩

#print axioms Gates.slot_one
#print axioms Gates.slot_static
#print axioms Gates.d_one
#print axioms Gates.moved_free
#print axioms Gates.size
end PuzzleLogic
