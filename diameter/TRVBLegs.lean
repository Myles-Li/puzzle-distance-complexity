-- SPDX-License-Identifier: MIT
-- 为 Coarse.Valid 提供与坐标无关的全部交口字段。每个生成图都无条件满足。
import MarkedChain

namespace DirectedTRVB
open Hub Tube Junction Marked
variable {W : Type} [DecidableEq W] (e : Enum W) (d : Digraph W)
    (b : Bool) (cost : Nat → Nat)

def real (j : Nat) := ∃ a, idHub e a = j

theorem four_distinct (a : Hub W) : Apart (arms d a) := by
  cases a with
  | arc x =>
    cases h : x.1 <;> cases t : d.target x <;> simp [arms,h,t,attach,Apart]
  | q | p => simp [arms,Apart]

theorem leg_count {v : Nat} (h : real e v) :
    ((net e d b cost).legs v).length = 4 := by
  obtain ⟨a,rfl⟩ := h
  rw [net,encoded,List.length_map,four]

theorem leg_distinct {v : Nat} (h : real e v) :
    Junction.distinct ((net e d b cost).legs v) := by
  obtain ⟨a,rfl⟩ := h
  rw [net,encoded]
  exact apart_map (four_distinct d a) (fun _ _ _ _ h => pipe_inj e b a h)

theorem joint {v : Nat} (h : real e v) (i : Bool)
    (mem : Q i ∈ (net e d b cost).legs v) : P ∈ (net e d b cost).legs v := by
  obtain ⟨a,rfl⟩ := h
  have eq := (split_label e d b cost i a).mp mem
  subst a
  exact (tip_legs e d b i cost).1

def lead : Hub W → Tube W
  | arc x => direct x.1 true
  | q w s => spoke w s false
  | p w s => tooth w s

theorem lead_safe (a : Hub W) : lead a ≠ cut := by cases a <;> simp [lead,cut]

theorem lead_head (a : Hub W) :
    ((net e d b cost).legs (idHub e a)).head? = some (virtualPipe e false (lead a)) := by
  rw [net,encoded,←common_label e b a (lead a) (lead_safe a)]
  cases a <;> rfl

theorem arc_second (w : W) (s : Bool) :
    ((net e d b cost).legs (idHub e (arc (some w,s)))).get? 1 =
      some (virtualPipe e false (spoke w true s)) := by
  rw [net,encoded,←common_label e b (arc (some w,s)) (spoke w true s) (by simp [cut])]
  rfl

theorem tip_second (i : Bool) :
    ((net e d b cost).legs (idHub e (arc (tip b i)))).get? 1 = some (Q i) := by
  rw [net,encoded,tip_tag]
  change some (virtualPipe e (!i) cut) = _
  simp [virtualPipe,cut,root]

theorem from_tip (b t : Bool) : ∃ i : Bool, (none,t) = (tip b i : Edge W) := by
  by_cases h : t = b
  · exact ⟨true,by simp [tip,h]⟩
  · exact ⟨false,by cases b <;> cases t <;> simp_all [tip]⟩

theorem arc_unique (x y : Edge W) (same : x.1 = y.1)
    (eq : (net e d b cost).legs (idHub e (arc x)) =
          (net e d b cost).legs (idHub e (arc y))) : x = y := by
  obtain ⟨v,s⟩ := x
  obtain ⟨w,t⟩ := y
  change v = w at same
  subst w
  cases v with
  | some w =>
    have q := congrArg (fun l : List Nat => l.get? 1) eq
    simp only [arc_second] at q
    have z := virtual_inj e false (Option.some.inj q)
    exact Prod.ext rfl (Tube.spoke.inj z).2.2
  | none =>
    obtain ⟨i,ei⟩ := from_tip (W := W) b s
    obtain ⟨j,ej⟩ := from_tip (W := W) b t
    rw [ei,ej] at eq ⊢
    have q := congrArg (fun l : List Nat => l.get? 1) eq
    simp only [tip_second] at q
    have ij : i = j := by cases i <;> cases j <;> simp [Q] at q ⊢
    rw [ij]

theorem identify {v w : Nat} (hv : real e v)
    (eq : (net e d b cost).legs v = (net e d b cost).legs w) : v = w := by
  have hw : real e w := legal e d _ _ _ (by
    change ((net e d b cost).legs w).length = 4
    rw [←eq,leg_count e d b cost hv])
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨y,rfl⟩ := hw
  have he := congrArg List.head? eq
  rw [lead_head,lead_head] at he
  have same := virtual_inj e false (Option.some.inj he)
  cases x <;> cases y <;> simp [lead] at same
  · exact congrArg (fun z => idHub e (arc z)) (arc_unique e d b cost _ _ same eq)
  · obtain ⟨rfl,rfl⟩ := same
    rfl
  · obtain ⟨rfl,rfl⟩ := same
    rfl

theorem legs_in {v j : Nat} (hv : real e v)
    (mem : j ∈ (net e d b cost).legs v) : j ∈ ids e := by
  obtain ⟨a,rfl⟩ := hv
  rw [net,encoded] at mem
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,eq⟩ := label_choice e b a
  rw [eq]
  by_cases h : t = root
  · simp [h,virtualPipe,ids]
  · have hm := (virtual_left e i t).mpr h
    rcases List.mem_cons.mp hm with eq | r
    · cases i <;> simp [ids,eq]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r))

theorem free (v : Nat) : (net e d b (fun _ => 0)).weight v = 0 := rfl

-- 一旦画图器提供端口次序，以下字段只是查表。
structure Fields (g : Net) (Q : Bool → Nat) (P : Nat) (real : Nat → Prop) : Prop where
  count : ∀ v, real v → (g.legs v).length = 4
  distinct : ∀ v, real v → Junction.distinct (g.legs v)
  identify : ∀ v w, real v → g.legs v = g.legs w → v = w
  free : ∀ v, real v → g.weight v = 0
  joint : ∀ v, real v → ∀ i, Q i ∈ g.legs v → P ∈ g.legs v

theorem fields : Fields (net e d b (fun _ => 0)) Q P (real e) :=
  ⟨fun _ => leg_count _ _ _ _,fun _ => leg_distinct _ _ _ _,
    fun _ _ => identify _ _ _ _,fun _ _ => rfl,fun _ => joint _ _ _ _⟩

#print axioms fields
end DirectedTRVB

