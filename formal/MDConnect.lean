-- SPDX-License-Identifier: MIT
-- 在每对相邻逻辑调用之间插入一段真实导线，最后一段导线通向根的入口。
import MDWeave
import MDFrame
import MDCallResult
import MDRoadProof
namespace MDCalls
open MDFlow MDScene MDVisit MDJoin
set_option maxHeartbeats 1600000
variable {T C X : Type} {w : Wire T C} {s : Split w X} {L : Layout s}

def chainLog (L : Layout s) (p : Wide T C X) : Calls T C X → Log (Units T C X)
  | [] => [(.inr p,L.outp p,L.inp (s.next p))]
  | (i,o)::cs => (.inr p,L.outp p,L.inp (s.next p))::
      (.inl (node i),L.inp (some i),L.outp (some o))::chainLog L (some o) cs

theorem chain_trail (L : Layout s) {p : Wide T C X} {cs : Calls T C X}
    (r : Run s.next p cs) : Trail (L.outp p) (edges (chainLog L p cs)) (L.inp none) := by
  induction r with
  | stop eq => rw [chainLog,eq]; exact .cons .nil
  | step eq _ ih => rw [chainLog,eq]; exact .cons (.cons ih)

variable [DecidableEq T] [DecidableEq C] [DecidableEq X]

theorem pick_gate (L : Layout s) (g : Node T C X) (p : Wide T C X)
    (cs : Calls T C X) :
    select (.inl g) (chainLog L p cs)=localWord L g cs := by
  induction cs generalizing p with
  | nil => simp [chainLog,select,localWord,actual,project]
  | cons u cs ih =>
    obtain ⟨i,o⟩ := u
    rw [chainLog,select,if_neg (by simp),select,ih]
    by_cases eq : node i=g <;> simp [localWord,actual,project,eq]


noncomputable local instance (priority := high) decList (x : Mark T C X) (xs : List (Mark T C X)) :
    Decidable (x∈xs) := Classical.propDecidable _

theorem road_head (L : Layout s) (p u : Wide T C X) (ρ : T → Bool)
    (xs : List (Mark T C X)) (clean : Fresh xs) :
    select (.inr u) (chainLog L p (build ρ xs))=
    (if p=u then [(L.outp u,L.inp (s.next u))] else [])++
    (match u with
    | none => []
    | some i => if (wideOut ρ i : Mark T C X)∈xs then [(L.outp u,L.inp (s.next u))] else []) := by
  induction xs generalizing p with
  | nil =>
    cases u <;> simp only [build,List.map_nil,chainLog,select,Sum.inr.injEq] <;>
      split <;> simp_all
  | cons j xs ih =>
    change select _ (chainLog L p ((j,wideOut ρ j)::build ρ xs))=_
    simp only [chainLog,select,ih _ clean.2,Sum.inr.injEq]
    cases u with
    | none =>
      by_cases e : p=none <;> simp [e]
    | some i =>
      have eq : wideOut ρ j=i ↔ wideOut ρ i=j := by
        constructor
        · intro he; rw [←he,wideOut_twice]
        intro he; rw [←he,wideOut_twice]
      by_cases h : p=some i <;> by_cases g : wideOut ρ i=j
      · simp [h,eq,g,clean.1]
      · simp [h,eq,g]
      · simp [h,eq,g,clean.1]
      · simp [h,eq,g]

variable {ρ : T → Bool} {xs : List (Mark T C X)}

theorem pick_road (L : Layout s) (u : Wide T C X) (v : WideValid s ρ xs) :
    select (.inr u) (chainLog L none (build ρ xs))=[(L.outp u,L.inp (s.next u))] := by
  rw [road_head _ _ _ _ _ v.clean]
  cases u <;> simp [v.every]

variable {guard : T} {mounts : Node T C X → Mount}
  (e : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)

theorem delivered (v : WideValid s ρ xs) :
    ∃ w t, Trail (L.outp none) w (L.inp none) ∧
      Play true (figure e r h).base w t ∧ Settled t ∧
      w.length=amount (figure e r h).base+(if ρ guard then 2 else 0) ∧
      ∀ x y, (x,y)∈w → ∃ i, ends ((figure e r h).part i) x y := by
  obtain ⟨route,_,localOK⟩ := forward h v
  apply Dock.write _ (chain_trail L route)
      (fun m => ((figure_start e r h _).mp m).2 rfl) (ρ guard) (.inl (.inl guard))
  rintro (g|u)
  · rw [pick_gate]
    simpa only [Works,Bool.and_eq_true,decide_eq_true_eq,Sum.inl.injEq] using localOK g
  rw [pick_road L u v,if_neg (by simp)]
  exact (road_legal (r.link u) (r.single u) _).mpr rfl

-- 入口处若还有可读单元，则目的坐标的唯一性决定了下一项的名字。
def Stream {I : Type} (D : Dock I) (x : Cell) (l : Log I) (y : Cell) :=
  Trail x (edges l) y ∧
    ∀ i a b, (i,a,b)∈l → a∈(D.part i).ins ∧ b∈(D.part i).outs

theorem Stream.peel {I : Type} {D : Dock I} {x y : Cell} {l : Log I} {i : I}
    (ok : Stream D x l y) (last : y∉D.base.map Prod.snd) (entry : x∈(D.part i).ins) :
    ∃ b tail, l=(i,x,b)::tail ∧ b∈(D.part i).outs ∧ Stream D b tail y := by
  obtain ⟨trail,ports⟩ := ok
  cases l with
  | nil =>
    change Trail x [] y at trail
    cases trail
    exact False.elim (last ((D.mapped _).mpr
      ⟨i,((D.well i).target _).mpr (mem_cat.mpr (.inr entry))⟩))
  | cons k l =>
    obtain ⟨j,a,b⟩ := k
    change Trail x ((a,b)::edges l) y at trail
    cases trail with
    | cons more =>
      obtain ⟨ha,hb⟩ := ports j x b (by simp)
      have eq := D.dst i j x (mem_cat.mpr (.inr entry)) (mem_cat.mpr (.inr ha))
      subst j
      exact ⟨b,l,rfl,hb,more,fun _ _ _ m => ports _ _ _ (List.mem_cons_of_mem _ m)⟩

theorem Stream.end_here {I : Type} {D : Dock I} {x : Cell} {l : Log I}
    (ok : Stream D x l x) (last : x∉D.base.map Prod.snd) : l=[] := by
  obtain ⟨trail,ports⟩ := ok
  cases l with
  | nil => rfl
  | cons k l =>
    obtain ⟨i,a,b⟩ := k
    have eq : a=x := by cases trail; rfl
    subst a
    have hit := (ports i x b (by simp)).1
    exact False.elim (last ((D.mapped _).mpr
      ⟨i,((D.well i).target _).mpr (mem_cat.mpr (.inr hit))⟩))

theorem recover (n : Nat) (p : Wide T C X) (l : Log (Units T C X)) (len : l.length≤n)
    (ok : Stream (figure e r h) (L.outp p) l (L.inp none)) :
    ∃ cs, Run s.next p cs ∧ Matched cs ∧ l=chainLog L p cs := by
  have last : L.inp none∉(figure e r h).base.map Prod.snd :=
    fun m => ((figure_end e r h _).mp m).2 rfl
  induction n generalizing p l with
  | zero =>
    obtain ⟨b,tail,eql,_⟩ := ok.peel last
      (show L.outp p ∈ ((figure e r h).part (.inr p)).ins from by change _∈[L.outp p]; simp)
    simp [eql] at len
  | succ n ih =>
    obtain ⟨b,tail,eql,hit,more⟩ := ok.peel last
      (show L.outp p ∈ ((figure e r h).part (.inr p)).ins from by change _∈[L.outp p]; simp)
    change b∈[L.inp (s.next p)] at hit
    have eq : b=L.inp (s.next p) := by simpa using hit
    subst b
    cases step : s.next p with
    | none =>
      rw [step] at more
      refine ⟨[],.stop step,by simp [Matched],?_⟩
      rw [eql,more.end_here last,chainLog]
    | some i =>
      rw [step] at more
      have enter : L.inp (some i)∈((figure e r h).part (.inl (node i))).ins :=
        h.ins.mpr ⟨i,rfl,rfl⟩
      obtain ⟨c,rest,eqr,out,todo⟩ := more.peel last enter
      obtain ⟨o,io,ec⟩ := h.outs.mp out
      subst c
      simp only [eql,eqr,List.length_cons] at len
      obtain ⟨cs,path,aligned,eqc⟩ := ih (some o) rest (by omega) todo
      refine ⟨(i,o)::cs,.step step path,?_,?_⟩
      · intro u m
        rcases List.mem_cons.mp m with eq|w
        · subst u; exact io.symm
        exact aligned u w
      rw [chainLog,eql,step,eqr,eqc]

theorem extracted {v : Word} {t : Stock} (trail : Trail (L.outp none) v (L.inp none))
    (play : Play false (figure e r h).base v t) (done : Settled t) :
    WidePossible s guard false := by
  let D := figure e r h
  have start : D.exterior (L.outp none) := by
    intro i a
    exact ((figure_start e r h _).mp ((D.mapped _).mpr
      ⟨i,((D.well i).source _).mpr (mem_cat.mpr (.inl a))⟩)).2 rfl
  have last : D.exterior (L.inp none) := by
    intro i a
    exact ((figure_end e r h _).mp ((D.mapped _).mpr
      ⟨i,((D.well i).target _).mpr (mem_cat.mpr (.inl a))⟩)).2 rfl
  obtain ⟨l,path,port,localOK⟩ := Dock.read trail play done start last
  obtain ⟨cs,run,same,rfl⟩ := recover e r h l.length none l (Nat.le_refl _) ⟨path,port⟩
  apply (possible h).mp
  refine ⟨cs,run,same,?_⟩
  intro g
  have onGate := localOK (.inl g)
  rw [pick_gate] at onGate
  exact onGate

end MDCalls
#print axioms MDCalls.delivered
#print axioms MDCalls.extracted

