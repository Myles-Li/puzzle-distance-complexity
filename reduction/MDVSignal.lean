-- SPDX-License-Identifier: MIT
import MDVRoute
/-!
一次逐边读回。第 t 个调用门的右下核心格到左下核心格的有向空格步，
恰好指示该门是否选择模式一。任何其他门或导线都不能伪造此步。
-/
namespace MDJoin.Tape
open MDVisit MDScene
variable {I : Type} [DecidableEq I] {D : Dock I} {e l : Log I}
    {a b x y : Cell} {i : I}

theorem mem_select : (x,y)∈select i e ↔ (i,x,y)∈e := by
  induction e with
  | nil => simp [select]
  | cons h e ih =>
    obtain ⟨j,u,v⟩ := h
    by_cases eq : j=i
    · subst j; simp [select,ih]
    simp [select,eq,ih,Ne.symm eq]

theorem properly (s : D.Splice a l b e) : D.proper e := by
  induction s with
  | stop => intro i x y h; contradiction
  | @part _a _b _c _j _v _cs _r enter visit _ ih =>
    intro i x y hit
    rcases mem_cat.mp hit with here|tail
    · obtain ⟨⟨u,w⟩,m,eq⟩ := List.mem_map.mp here
      cases eq
      exact Dock.pass_scope visit (.inl enter) m
    exact ih _ _ _ tail

theorem owned (s : D.Splice a l b e) (pin : x∈(D.part i).core) :
    (x,y)∈edges e ↔ (x,y)∈select i e := by
  rw [mem_select,edges,List.mem_map]
  constructor
  · rintro ⟨⟨j,u,v⟩,m,eq⟩
    change (u,v)=(x,y) at eq
    cases eq
    have onPort := (properly s _ _ _ m).1
    have same := D.dst i j _ (mem_cat.mpr (.inl pin)) (mem_cat.mpr onPort.symm)
    subst j; exact m
  exact fun h => ⟨_,h,rfl⟩

end MDJoin.Tape

namespace MDVisit
def signal : Cell × Cell := ((1,1),(0,1))

theorem ordinarySignal {b : Bool} {cs : Word} (m : cs∈tapWords b) :
    signal∈join (emit tap cs) ↔ b=true := by
  simp [tapWords,callsOf] at m
  rcases m with rfl|rfl|rfl <;> cases b <;> decide

theorem guardSignal {b : Bool} {cs : Word} (m : cs∈backupWords b) :
    signal∈join (if b then Guard.ten cs else emit backup cs) ↔ b=true := by
  simp [backupWords,callsOf] at m
  rcases m with rfl|rfl|rfl <;> cases b <;> decide

theorem mappedSignal (m : Mount) (parts : List Word) :
    m.pair signal∈join (parts.map m.map) ↔ signal∈join parts := by
  rw [m.join_eq]
  exact m.mapped _ _ _


end MDVisit

namespace MDCalls.RouteBook
open MDVisit MDJoin MDFlow MDScene
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2000
variable {T C X : Type} {w : Wire T C} {s : Split w X}
   {L : Layout s} [DecidableEq T] {guard : T} {mounts : Node T C X → Mount}
   (en : DirectedTRVB.Enum (Units T C X)) (r : Ready L) (h : Installed L guard mounts)
   [DecidableEq C] [DecidableEq X]
   {ρ : T → Bool} {xs : List (Mark T C X)}

def key (mounts : Node T C X → Mount) (t : T) := (mounts (.inl t)).pair signal

theorem planted (t : T) :
    (key mounts t).1∈((figure en r h).part (.inl (.inl t))).core := by
  change (mounts (.inl t)).atCell (1,1)∈
    ((mounts (.inl t)).install (piece (C:=C) (X:=X) guard (.inl t))).core
  apply ((mounts (.inl t)).inside _ _).mpr
  by_cases eq : t=guard <;> simp [piece,eq,backup,tap]

theorem signal_plan (installed : Installed L guard mounts) (valid : WideValid s ρ xs) (t : T) :
    key mounts t ∈ join (plans L guard mounts (ρ guard) (series L ρ xs) (.inl (.inl t))) ↔
      ρ t=true := by
  have raw := complete valid guard (.inl t)
  rw [plans,Tape.table,series,pick_gate,installed.local_eq (build_matched ρ xs)]
  by_cases eq : t=guard
  · subst t
    have mem : rawWord guard (.inl guard) (build ρ xs)∈backupWords (ρ guard) :=
      by simpa [choices,backupWords] using raw
    have target := guardSignal mem
    cases bit : ρ guard
    · rw [bit] at target
      simp only [key,write,Bool.false_eq_true,false_and,if_false,serve,piece,if_true,
        Mount.reverse_word,mappedSignal]
      simpa using target
    · rw [bit] at target
      simp only [key,write,and_self,if_true,Guard.bail,Mount.reverse_word,mappedSignal]
      simpa using target
  have mem : rawWord guard (.inl t) (build ρ xs)∈tapWords (ρ t) :=
    by simpa [choices,tapWords,eq] using raw
  simp only [key,write,eq,and_false,if_false,serve,piece,Mount.reverse_word,mappedSignal]
  exact ordinarySignal mem




theorem raw_signal (en' : DirectedTRVB.Enum (Units T C X)) (draw : Ready L)
    (installed : Installed L guard mounts) (root : Root L) (v : WideValid s ρ xs) (t : T) :
    key mounts t ∈ print L guard mounts ρ xs ↔ ρ t=true := by
  have g := series_good en' draw installed root v
  have cert := checked en' draw installed g.2
  obtain ⟨joined,localSteps⟩ := Tape.play _ g.1 (D:=figure en' draw installed)
    (fun i => (cert i).1)
  have pin := planted en' draw installed t
  have x0 := (figure_safe en' draw installed root _ (.inr pin) (.inr pin)).1.1
  have x1 : (key mounts t).1≠(0,1) :=
    fun eq => finish_clear en' draw installed root _ (eq ▸ pin)
  have head : key mounts t ≠ ((0,0),(1,0)) := fun eq => x0 (congrArg Prod.fst eq)
  have last : key mounts t ≠ ((0,1),(0,0)) := fun eq => x1 (congrArg Prod.fst eq)
  rw [print,word,surround,List.mem_cons,mem_cat]
  simp only [head,last,List.mem_cons,List.not_mem_nil,or_false,false_or]
  change ((key mounts t).1,(key mounts t).2) ∈ edges _ ↔ _
  rw [Tape.owned joined pin,localSteps]
  exact signal_plan installed v t

#print axioms raw_signal

end MDCalls.RouteBook
