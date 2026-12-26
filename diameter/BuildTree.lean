-- SPDX-License-Identifier: MIT
-- 可执行的接入顺序算法。每轮选取首个接触旧管的交口，其余次序不变。
import MarkedChain
namespace CutTree
open Junction
variable {g : Net} {u l vs : Tubes} {v : Nat}

def hasOld (u : Tubes) : Tubes → Bool
  | [] => false
  | i::t => if i ∈ u then hasOld u t else true

theorem old_spec : hasOld u l = true ↔ ∃ i, i ∈ l ∧ i ∉ u := by
  induction l with
  | nil => simp [hasOld]
  | cons i l ih =>
    rw [hasOld]
    split
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨x,hx,nx⟩
        exact ⟨x,List.mem_cons_of_mem _ hx,nx⟩
      · rintro ⟨x,hx,nx⟩
        exact ⟨x,(List.mem_cons.mp hx).resolve_left (fun e => nx (e.symm ▸ h)),nx⟩
    · rename_i h
      exact ⟨fun _ => ⟨i,by simp,h⟩,fun _ => rfl⟩

def pull (g : Net) (u : Tubes) : Tubes → Option (Nat × Tubes)
  | [] => none
  | v::vs =>
    if hasOld u (g.legs v) then some (v,vs)
    else match pull g u vs with
      | none => none
      | some (w,r) => some (w,v::r)

def Ready (g : Net) (u vs : Tubes) :=
  ∃ a, a ∈ vs ∧ ∃ j, j ∈ g.legs a ∧ j ∉ u

theorem next_ready (cv : Covered g u vs) (pos : 0 < u.length) : Ready g u vs := by
  apply Classical.byContradiction
  intro h
  have all : ∀ i, i ∉ u := by
    apply cv (fun i => i ∉ u) (fun _ h => h)
    intro v hv x hx y hy
    exact ⟨fun nx => False.elim (h ⟨v,hv,x,hx,nx⟩),
      fun ny => False.elim (h ⟨v,hv,y,hy,ny⟩)⟩
  cases u with
  | nil => contradiction
  | cons x xs => exact all x (by simp)

theorem pull_spec (ok : Ready g u vs) :
    ∃ v r, pull g u vs = some (v,r) ∧ (∃ j, j ∈ g.legs v ∧ j ∉ u) ∧
      r.length + 1 = vs.length ∧ (∀ x, x ∈ vs ↔ x = v ∨ x ∈ r) := by
  induction vs with
  | nil => obtain ⟨_,h,_⟩ := ok; contradiction
  | cons a vs ih =>
    rw [pull]
    split
    · rename_i h
      exact ⟨a,vs,rfl,old_spec.mp h,rfl,fun _ => List.mem_cons⟩
    · rename_i h
      have tail : Ready g u vs := by
        obtain ⟨b,hb,s⟩ := ok
        exact ⟨b,(List.mem_cons.mp hb).resolve_left (fun e => h (old_spec.mpr (e ▸ s))),s⟩
      obtain ⟨v,r,eq,touch,len,mem⟩ := ih tail
      refine ⟨v,a::r,by simp [eq],touch,by simp [len],?_⟩
      intro x
      simp only [List.mem_cons,mem]
      exact or_left_comm

def arrange (g : Net) : Nat → Tubes → Tubes → Tubes
  | 0,_,_ => []
  | n+1,u,vs =>
    match pull g u vs with
    | none => []
    | some (a,r) => a :: arrange g n (unvisited u (g.legs a)) r

theorem arrange_spec (n : Nat) (size : vs.length = n) (du : distinct u)
    (four : ∀ v, v ∈ vs → (g.legs v).length = 4) (cv : Covered g u vs)
    (budget : 3 * vs.length ≤ u.length) :
    let ws := arrange g n u vs
    Tree g u ws ∧ ws.length = vs.length ∧ (∀ v, v ∈ ws ↔ v ∈ vs) := by
  induction n generalizing u vs with
  | zero =>
    cases vs with
    | cons => contradiction
    | nil =>
      cases u with
      | nil => exact ⟨.done,rfl,fun _ => Iff.rfl⟩
      | cons b t =>
        have no := cv (fun i => i ∉ b::t) (fun _ h => h) (by simp) b
        exact False.elim (no (by simp))
  | succ n ih =>
    obtain ⟨v,r,chosen,leg,len,mem⟩ := pull_spec (next_ready cv (by omega))
    obtain ⟨dd,rem,_,strict⟩ := removal (l := g.legs v) du
    have hv4 := four v ((mem v).mpr (Or.inl rfl))
    have small := strict leg
    have cv' : Covered g (unvisited u (g.legs v)) r := by
      intro f seed flat
      apply cv f (fun x hx => seed x (fun h => hx ((rem x).mp h).1))
      intro w hw
      rcases (mem w).mp hw with e | hr
      · subst w
        have onleg : ∀ i, i ∈ g.legs v → f i :=
          fun i hi => seed i (fun h => ((rem i).mp h).2 hi)
        exact fun x hx y hy => ⟨fun _ => onleg y hy, fun _ => onleg x hx⟩
      · exact flat w hr
    obtain ⟨tr,sw,ms⟩ := ih (vs := r) (by omega) dd
      (fun w h => four w ((mem w).mpr (.inr h))) cv' (by omega)
    have hcount := tr.count
    simp only [arrange,chosen]
    refine ⟨.grow hv4 leg (by omega) tr, by simp only [List.length_cons]; omega,?_⟩
    intro w
    rw [List.mem_cons,ms,mem]

theorem reorder (tr : Tree g u vs) (du : distinct u) (l : Tubes)
    (len : l.length = vs.length) (sel : ∀ x, x ∈ l ↔ x ∈ vs) :
    let ws := arrange g l.length u l
    Tree g u ws ∧ ws.length = vs.length ∧ (∀ v, v ∈ ws ↔ v ∈ vs) := by
  have four : ∀ v, v ∈ l → (g.legs v).length = 4 :=
    fun v hv => four_legs tr v ((sel v).mp hv)
  have cv : Covered g u l :=
    fun f seed flat => covered tr du f seed (fun a ha => flat a ((sel a).mpr ha))
  obtain ⟨ht,hl,hm⟩ := arrange_spec l.length rfl du four cv
    (by have h := tr.count; omega)
  exact ⟨ht,hl.trans len,fun v => (hm v).trans (sel v)⟩

end CutTree

namespace DirectedTRVB
open CutTree Marked Cubic Junction
variable {W I : Type} [DecidableEq W]

def build (e : Enum W) (d : Digraph W) (b i : Bool) (cost : Nat → Nat)
    (p : Link W → Bool) : List Nat :=
  let l := (selection e (project p)).map (idHub e)
  arrange (net e d b cost) l.length (remaining e i) l

theorem build_correct (e : Enum W) (d : Digraph W) (b i : Bool) (cost : Nat → Nat)
    {p : Link W → Bool} (h : Hamilton d p) (val : p (.free (outer b)) = !i) :
    let ws := build e d b i cost p
    Tree (net e d b cost) (remaining e i) ws ∧ ws.length = count e ∧
    (∀ a, idHub e a ∈ ws ↔ kept (project p) a) ∧
    insert (readArcs e ws) = p := by
  have orbit := compress h
  obtain ⟨vs,tr,len,mem⟩ := forward (b := b) (i := i) e cost orbit val
  let l := (selection e (project p)).map (idHub e)
  have len' : l.length = vs.length := by
    rw [len]
    exact (List.length_map _ _).trans (selection_len e _)
  have sel : ∀ x, x ∈ l ↔ x ∈ vs := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
      exact (mem a).mpr ((selected e orbit.1 a).mp ha)
    · intro hx
      obtain ⟨a,rfl⟩ := legal e d _ _ x (four_legs tr x hx)
      exact List.mem_map.mpr ⟨a,(selected e orbit.1 a).mpr ((mem a).mp hx),rfl⟩
  obtain ⟨t,sz,all⟩ := reorder tr (remaining_clean e i) l len' sel
  let ws := build e d b i cost p
  have same : ∀ a, idHub e a ∈ ws ↔ kept (project p) a :=
    fun a => (all _).trans (mem a)
  have eq : readArcs e ws = project p := by
    funext x
    have q : readArcs e ws x = true ↔ project p x = true :=
      (read_iff e ws x).symm.trans (same (.arc x))
    cases hx : readArcs e ws x <;> cases hy : project p x <;> simp_all
  exact ⟨t,sz.trans len,same,(congrArg insert eq).trans (restored h.1)⟩

end DirectedTRVB

