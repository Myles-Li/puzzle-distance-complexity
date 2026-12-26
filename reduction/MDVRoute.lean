-- SPDX-License-Identifier: MIT
import MDVWords
import MDConnect
/-! 每一份完整模式到明确空格轨迹，从实际步字读出全部模式位。 -/
namespace MDCalls.RouteBook
open MDFlow MDScene MDVisit MDJoin Parking Belt.Reversed
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {T C X : Type} {w : Wire T C} {s : Split w X}
   {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
   (en : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)
   [DecidableEq C] [DecidableEq X]
   {ρ σ : T → Bool} {xs ys : List (Mark T C X)}

def series (L : Layout s) (ρ : T → Bool) (xs : List (Mark T C X)) :=
  chainLog L none (build ρ xs)

theorem series_size (L : Layout s) (ρ : T → Bool) (xs : List (Mark T C X)) :
    (series L ρ xs).length=2*xs.length+1 := by
  suffices ∀ p, (chainLog L p (build ρ xs)).length=2*xs.length+1 by exact this _
  induction xs with
  | nil => intro p; rfl
  | cons x xs ih =>
    intro p
    change (chainLog L p ((x,wideOut ρ x)::build ρ xs)).length=_
    rw [chainLog,List.length_cons,List.length_cons,List.length_cons,ih]; omega

theorem series_good (root : Root L) (v : WideValid s ρ xs) :
    Good (figure en r h) guard (ρ guard) (series L ρ xs) := by
  obtain ⟨route,_,localOK⟩ := forward h v
  refine ⟨?_,?_⟩
  · have tr := chain_trail L route
    rw [root.output,root.input] at tr
    exact tr
  unfold series
  rintro (g|u)
  · rw [pick_gate]
    simpa only [Works,Bool.and_eq_true,decide_eq_true_eq,Sum.inl.injEq] using localOK g
  rw [pick_road L u v,if_neg (by simp)]
  exact (road_legal (r.link u) (r.single u) _).mpr rfl

def print (L : Layout s) (guard : T) (mounts : Node T C X → Mount)
    (ρ : T → Bool) (xs : List (Mark T C X)) :=
  word L guard mounts (ρ guard) (series L ρ xs)

def inspect (guard : T) (mounts : Node T C X → Mount) (l : Log (Units T C X))
    (t : T) : Bool :=
  let M := mounts (.inl t)
  decide ((M.atCell (tapIn (decide (t=guard)) true), M.atCell callOut)
    ∈select (.inl (.inl t)) l)

theorem recognize (localOK : Installed L guard mounts) (valid : WideValid s ρ xs) :
    inspect guard mounts (series L ρ xs)=ρ := by
  funext t
  have b := congrFun (read_back valid guard) t
  have localEq := localOK.local_eq (build_matched ρ xs) (.inl t)
  unfold inspect series
  rw [pick_gate,localEq]
  simp only [MDCalls.read] at b
  simpa only [Mount.mapped] using b


def parse (D : Dock (Units T C X)) (guard : T) (mounts : Node T C X → Mount)
    (ws : Word) : T → Bool :=
  inspect guard mounts (Tape.readLog D ws)

theorem run (root : Root L) (v : WideValid s ρ xs) :
    let tags := shell (figure en r h).base
    let ws := print L guard mounts ρ xs
    MDJoin.Follows L.n (board L.n tags) ws (rowGoal L.n) ∧
    ws.length=amount tags+(if ρ guard then 2 else 0) ∧
    parse (figure en r h) guard mounts ws=ρ ∧
    ticks L guard mounts (ρ guard) (series L ρ xs)≤Tape.cost (2*xs.length+1) ws.length := by
  dsimp only
  obtain ⟨path,len,log,rate⟩ := encode en r h root (series_good en r h root v)
  rw [series_size] at rate
  refine ⟨path,len,?_,rate⟩
  rw [parse,print,log]
  exact recognize h v

theorem series_of_word (root : Root L) {ws : Word}
    (real : MDJoin.Follows L.n (board L.n (shell (figure en r h).base)) ws (rowGoal L.n))
    (eq : ws.length=amount (shell (figure en r h).base)) :
    ∃ ψ ys, WideValid s ψ ys ∧ ψ guard=false ∧
      Tape.readLog (figure en r h) ws=series L ψ ys ∧ print L guard mounts ψ ys=ws := by
  obtain ⟨⟨trail,allow⟩,exactWord,ports⟩ := decode en r h root real eq
  let l := Tape.readLog (figure en r h) ws
  have visible : Stream (figure en r h) (L.outp none) l (L.inp none) := by
    rw [root.output,root.input]; exact ⟨trail,ports⟩
  obtain ⟨cs,path,matched,ident⟩ := MDCalls.recover en r h l.length none l (Nat.le_refl _) visible
  have legal (g : Node T C X) : Legal (mounted guard mounts g) (localWord L g cs) := by
    have ok := allow (.inl g)
    change Legal ((figure en r h).part (.inl g)) (select (.inl g) l) at ok
    rw [ident,pick_gate] at ok
    exact ok
  obtain ⟨zero,valid,back⟩ := MDCalls.decode h path matched legal
  have link : l=series L (MDCalls.read guard cs) (cs.map Prod.fst) :=
    ident.trans (congrArg (chainLog L none) back)
  refine ⟨_,_,valid,zero,link,?_⟩
  rw [print,zero,←link]
  exact exactWord

theorem reverse (root : Root L) {ws : Word}
    (real : MDJoin.Follows L.n (board L.n (shell (figure en r h).base)) ws (rowGoal L.n))
    (eq : ws.length=amount (shell (figure en r h).base)) :
    let ψ := parse (figure en r h) guard mounts ws
    ∃ ys, WideValid s ψ ys ∧ ψ guard=false ∧ print L guard mounts ψ ys=ws := by
  obtain ⟨ψ,ys,v,zero,key,exactWord⟩ := series_of_word en r h root real eq
  dsimp only
  rw [parse,key,recognize h v]
  exact ⟨ys,v,zero,exactWord⟩

#print axioms run
#print axioms reverse

end MDCalls.RouteBook
