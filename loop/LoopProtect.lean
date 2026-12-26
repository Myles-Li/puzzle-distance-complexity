-- 把任意三文字以内的子句拆成两句，附上全局松弛变量。仍然至多三文字。
import LoopSparseEnum
namespace LoopLock.Sparse
open LoopLock.SAT (Formula Node Truth Choice Sat narrow Raw RawSat Three Port names numbered
  number occurs parse parse_sat get_mem)
open LoopLock.Network

def fstPort : List Port → List Port
  | [] => []
  | p::_ => [p]
def restPort : List Port → List Port
  | [] => []
  | _::ps => ps

def slack (cs : Raw) : Nat := (names cs).length+cs.length
def aux (cs : Raw) (j : Nat) : Nat := (names cs).length+j

def leftC (cs : Raw) (j : Nat) :=
  (slack cs,true)::(aux cs j,true)::fstPort (numbered cs j)
def rightC (cs : Raw) (j : Nat) :=
  (aux cs j,false)::restPort (numbered cs j)

def protectedC (cs : Raw) (j : Nat) : List Port :=
  if j<cs.length then leftC cs j
  else if j<2*cs.length then rightC cs (j-cs.length)
  else [(slack cs,false)]

def protect (cs : Raw) : Formula :=
  ⟨slack cs+1,2*cs.length+1,fun i j d => decide ((i,d) ∈ protectedC cs j)⟩

def within (ps : List Port) (k : Nat) : Prop := ∀ p, p ∈ ps → p.1<k

theorem part_cat (ps : List Port) : fstPort ps ++ restPort ps=ps := by
  cases ps <;> rfl

theorem number_limited (cs : Raw) (j : Nat) :
    within (numbered cs j) (names cs).length := by
  intro p hp
  unfold numbered at hp
  cases e : cs.get? j with
  | none => rw [e] at hp; simp at hp
  | some c =>
    rw [e] at hp
    obtain ⟨q,hq,m⟩ := List.mem_map.mp hp
    subst p
    exact index_lt (occurs (get_mem e) hq)

theorem parts_limited (cs : Raw) (j : Nat) :
    within (fstPort (numbered cs j)) (names cs).length ∧
    within (restPort (numbered cs j)) (names cs).length := by
  have h := number_limited cs j
  rw [←part_cat (numbered cs j)] at h
  exact ⟨fun p m => h p (mem_cat.mpr (Or.inl m)),fun p m => h p (mem_cat.mpr (Or.inr m))⟩

theorem protected_limited (cs : Raw) (j : Nat) :
    within (protectedC cs j) (slack cs+1) := by
  intro p m
  unfold protectedC at m
  split at m
  · rw [leftC,List.mem_cons,List.mem_cons] at m
    rcases m with e|e|h
    · subst p; simp
    · subst p; simp [slack,aux]; omega
    · have a := (parts_limited cs j).1 _ h
      unfold slack; omega
  · split at m
    · rw [rightC,List.mem_cons] at m
      rcases m with e|h
      · subst p; simp [slack,aux]; omega
      · have a := (parts_limited cs (j-cs.length)).2 _ h
        unfold slack; omega
    · simp at m
      subst p; simp

theorem protected_narrow {cs : Raw} (h : Three cs) : narrow (protect cs) := by
  have lim : ∀ j, (numbered cs j).length≤3 := by
    intro j
    unfold numbered
    cases e : cs.get? j with
    | none => simp
    | some c => simp [h c (get_mem e)]
  intro j _
  refine ⟨protectedC cs j,?_,fun _ _ m => by simpa [protect] using m⟩
  rw [protectedC]
  split
  · rw [leftC]
    cases numbered cs j <;> simp [fstPort]
  · split
    · have b := lim (j-cs.length)
      rw [rightC]
      cases e : numbered cs (j-cs.length) <;> rw [e] at b <;> simp [restPort] at b ⊢ <;> omega
    · simp

def Hits (x : Truth) (ps : List Port) : Prop := ∃ i, (i,x i) ∈ ps

theorem hits_cons (x : Truth) (ps : List Port) (k : Nat) (d : Bool) :
    Hits x ((k,d)::ps) ↔ x k=d ∨ Hits x ps := by
  constructor
  · rintro ⟨i,h⟩
    rcases List.mem_cons.mp h with a|m
    · cases a; exact Or.inl rfl
    · exact Or.inr ⟨i,m⟩
  · rintro (e|⟨i,h⟩)
    · subst d; exact ⟨k,List.mem_cons_self _ _⟩
    · exact ⟨i,List.mem_cons.mpr (Or.inr h)⟩

theorem hits_split (x : Truth) (ps : List Port) :
    Hits x ps ↔ Hits x (fstPort ps) ∨ Hits x (restPort ps) := by
  constructor
  · rintro ⟨i,h⟩
    rw [←part_cat ps] at h
    exact (mem_cat.mp h).elim (fun a => Or.inl ⟨i,a⟩) (fun b => Or.inr ⟨i,b⟩)
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · exact ⟨i,by rw [←part_cat ps]; exact mem_cat.mpr (Or.inl h)⟩
    · exact ⟨i,by rw [←part_cat ps]; exact mem_cat.mpr (Or.inr h)⟩

theorem hits_transfer {x y : Truth} {ps : List Port} {k : Nat}
    (w : within ps k) (eq : ∀ i, i<k → y i=x i) (h : Hits x ps) : Hits y ps := by
  obtain ⟨i,m⟩ := h
  exact ⟨i,by rw [eq i (w _ m)]; exact m⟩

theorem raw_hits (cs : Raw) :
    RawSat cs ↔ ∃ x, ∀ j, j<cs.length → Hits x (numbered cs j) := by
  rw [←parse_sat]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro j hj
    obtain ⟨i,_,m⟩ := h j hj
    exact ⟨i,by simpa [parse] using m⟩
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro j hj
    obtain ⟨i,m⟩ := h j hj
    exact ⟨i,number_limited _ _ _ m,by simpa [parse] using m⟩

theorem protected_hits (cs : Raw) :
    Sat (protect cs) ↔ ∃ x, ∀ j, j<2*cs.length+1 → Hits x (protectedC cs j) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro j hj
    obtain ⟨i,_,m⟩ := h j hj
    exact ⟨i,by simpa [protect] using m⟩
  · rintro ⟨x,h⟩
    refine ⟨x,?_⟩
    intro j hj
    obtain ⟨i,m⟩ := h j hj
    exact ⟨i,protected_limited _ _ _ m,by simpa [protect] using m⟩

#print axioms protected_narrow
end LoopLock.Sparse

namespace LoopLock.Sparse
open LoopLock.SAT (Formula Truth Choice Sat Raw RawSat names numbered)

theorem left_at {cs : Raw} {j : Nat} (h : j<cs.length) :
    protectedC cs j=leftC cs j := by rw [protectedC,if_pos h]

theorem right_at {cs : Raw} {j : Nat} (h : j<cs.length) :
    protectedC cs (cs.length+j)=rightC cs j := by
  rw [protectedC,if_neg (by omega),if_pos (by omega),show cs.length+j-cs.length=j by omega]

theorem last_at (cs : Raw) : protectedC cs (2*cs.length)=[(slack cs,false)] := by
  rw [protectedC,if_neg (by omega),if_neg (by omega)]

open Classical in
theorem protected_iff (cs : Raw) : Sat (protect cs) ↔ RawSat cs := by
  rw [protected_hits,raw_hits]
  constructor
  · rintro ⟨x,h⟩
    have off : x (slack cs)=false := by
      have a := h (2*cs.length) (by omega)
      rw [last_at,hits_cons] at a
      exact a.resolve_right (by simp [Hits])
    refine ⟨x,?_⟩
    intro j hj
    have l := h j (by omega)
    have r := h (cs.length+j) (by omega)
    rw [left_at hj,leftC,hits_cons,hits_cons,off] at l
    rw [right_at hj,rightC,hits_cons] at r
    rw [hits_split]
    rcases l with contra|b|c
    · cases contra
    · exact Or.inr (r.resolve_left (by rw [b]; decide))
    · exact Or.inl c
  · rintro ⟨x,h⟩
    let y := fun i => if i<(names cs).length then x i else if i=slack cs then false
        else decide (¬Hits x (fstPort (numbered cs (i-(names cs).length))))
    have ro : ∀ i, i<(names cs).length → y i=x i :=
      fun _ hi => by simp [y,hi]
    have off : y (slack cs)=false := by
      have ne : ¬slack cs<(names cs).length := by unfold slack; omega
      simp [y,ne]
    have auxv : ∀ j, j<cs.length → y (aux cs j)=
        decide (¬Hits x (fstPort (numbered cs j))) := by
      intro j hj
      have ne : ¬aux cs j<(names cs).length := by unfold aux; omega
      have nt : aux cs j≠slack cs := by unfold aux slack; omega
      have eq : aux cs j-(names cs).length=j := by unfold aux; omega
      simp [y,ne,nt,eq]
    refine ⟨y,?_⟩
    intro j hj
    by_cases l : j<cs.length
    · rw [left_at l,leftC,hits_cons,hits_cons,auxv j l]
      by_cases ok : Hits x (fstPort (numbered cs j))
      · exact Or.inr (Or.inr (hits_transfer (parts_limited _ _).1 ro ok))
      · exact Or.inr (Or.inl (decide_eq_true ok))
    · by_cases r : j<2*cs.length
      · let k := j-cs.length
        have b : k<cs.length := by dsimp only [k]; omega
        have eq : j=cs.length+k := by dsimp only [k]; omega
        rw [eq,right_at b,rightC,hits_cons,auxv k b]
        rcases (hits_split _ _).mp (h k b) with ok|ok
        · exact Or.inl (decide_eq_false (fun no => no ok))
        · exact Or.inr (hits_transfer (parts_limited _ _).2 ro ok)
      · rw [show j=2*cs.length by omega,last_at,hits_cons]
        exact Or.inl off

def defaultX (cs : Raw) : Truth := fun i => decide (i=slack cs)

def defaultW (cs : Raw) : Choice := fun j =>
  if j<cs.length then slack cs
  else if j<2*cs.length then aux cs (j-cs.length)
  else slack cs+1

theorem default_almost (cs : Raw) :
    Almost (protect cs) (defaultX cs) (defaultW cs) (2*cs.length) := by
  constructor
  · intro j _ hi
    change defaultW cs j < slack cs+1 at hi
    have m : (defaultW cs j,defaultX cs (defaultW cs j)) ∈ protectedC cs j := by
      by_cases a : j<cs.length
      · rw [left_at a]
        simp [leftC,defaultW,defaultX,a]
      · by_cases b : j<2*cs.length
        · have nt : aux cs (j-cs.length) ≠ slack cs := by unfold aux slack; omega
          rw [protectedC,if_neg a,if_pos b]
          simp [rightC,defaultW,defaultX,a,b,nt]
        · simp [defaultW,a,b] at hi
    simpa [protect] using m
  · change 2*cs.length < 2*cs.length+1
    omega
  · change slack cs+1 ≤ defaultW cs _
    rw [defaultW,if_neg (by omega),if_neg (by omega)]
    exact Nat.le_refl _
  · intro k b d
    change k < 2*cs.length+1 at b
    change defaultW cs k < slack cs+1
    rw [defaultW]
    split
    · omega
    · rw [if_pos (by omega)]
      unfold slack aux
      omega

#print axioms protected_iff
#print axioms default_almost
end LoopLock.Sparse
