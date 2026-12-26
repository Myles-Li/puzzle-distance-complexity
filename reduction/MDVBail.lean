-- SPDX-License-Identifier: MIT
import MDVTen
/-! 十步核验器的可靠性以及放宽走法的显式选择。 -/
namespace MDVisit
namespace Guard
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
variable {s t : Stock} {x y z : Cell} {w cs rev : Word} {parts : List Word}
  {q : Option Cell}

theorem lower_one (ok : MDScene.Fresh (s.map Prod.fst)) (step : md x y=1) :
    amount s ≤ amount (move s x y)+1 := by
  induction s with
  | nil => simp [move,amount]
  | cons a s ih =>
    obtain ⟨u,v⟩ := a
    obtain ⟨off,clean⟩ := ok
    change md u v+amount s ≤ amount ((if u=y then (x,v) else (u,v))::move s x y)+1
    by_cases eq : u=y
    · subst u
      rw [if_pos rfl,fixed_off off,amount]
      have close : md y v ≤ md x v + 1 := by unfold md at *; omega
      omega
    rw [if_neg eq,amount]
    have := ih clean
    omega

theorem lower (run : Play true s w t) (ok : MDScene.Fresh (s.map Prod.fst)) (done : Settled t) :
    amount s≤w.length := by
  induction run with
  | nil => rw [settled_price done]; exact Nat.zero_le _
  | @cons s t x y w act _ ih =>
    have bound := lower_one ok act.1
    have rest := ih (fresh_after (vacant_off act.2.1) ok) done
    rw [List.length_cons]; omega

theorem explore_ok (run : Play true s w t) (ok : MDScene.Fresh (s.map Prod.fst))
    (done : Settled t) (shape : Shape backup q w)
    (check : explore w.length s q rev=true) : test (rev.reverse++w)=true := by
  induction run generalizing q rev with
  | nil =>
    cases shape
    simp only [List.length_nil,explore,(settled_iff _).mpr done,if_true,and_self] at check
    rw [List.append_nil]
    exact check
  | @cons s t x y w act path ih =>
    cases shape with
    | cons start hit tail =>
      have low := lower (.cons act path) ok done
      rw [List.length_cons] at low
      rw [List.length_cons,explore,if_pos low] at check
      obtain ⟨near,off,z,m,_⟩ := act
      have act' : stepCheck true s x y=true := by
        simp only [stepCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true]
        refine ⟨⟨near,?_⟩,⟨y,z⟩,m,rfl,Or.inl trivial⟩
        rintro ⟨a,b⟩ valid eq
        change a=x at eq
        subst a
        exact off b valid
      have cand := List.all_eq_true.mp (List.all_eq_true.mp check x (entries_mem start)) (y,z) m
      rw [if_pos (show md x y=1 ∧ (y∈backup.core ∨ y∈backup.outs) ∧ stepCheck true s x y=true
        from ⟨near,hit,act'⟩)] at cand
      have found := ih (fresh_after (vacant_off off) ok) done tail cand
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using found

theorem classify (v : Visits backup cs parts) (ok : Paid backup (join parts)) :
    cs∈permitted ∧ (cs∈backupWords true → parts=ten cs) := by
  obtain ⟨⟨shape,t,path,done⟩,size⟩ := ok
  have check : explore (join parts).length backup.tiles none []=true := by
    rw [size]; exact ten_check
  have h : test (join parts)=true := explore_ok path backup_well.sourceFresh done shape check
  unfold test at h
  rw [v.chunks_join,v.read_join] at h
  exact of_decide_eq_true h


theorem ten_ready :
    permitted.all (fun cs =>
      visitCheck backup cs (ten cs) && playCheck true backup.tiles (join (ten cs)) &&
        decide ((join (ten cs)).length=amount backup.tiles+2))=true := by decide

theorem ten_ok (m : cs∈permitted) : Visits backup cs (ten cs) ∧ Paid backup (join (ten cs)) := by
  have h := List.all_eq_true.mp ten_ready cs m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have run := visit_ok h.1.1
  exact ⟨run,⟨run.shape,play_ok h.1.2⟩,h.2⟩

theorem exact_words : Extra backup cs ↔ cs∈backupWords false ∨ cs∈backupWords true := by
  constructor
  · rintro ⟨parts,v,ok⟩
    exact split_mem (classify v ok).1
  intro h
  have m : cs∈permitted := by
    rcases h with a|b
    · exact List.mem_append_of_mem_left _ a
    exact List.mem_append_of_mem_right _ b
  exact ⟨_,ten_ok m⟩

def bail (m : Mount) (cs : Word) := (ten (m.inv.map cs)).map m.map

theorem back_word (m : Mount) (cs : Word) : m.map (m.inv.map cs)=cs := by
  simp [Mount.map,List.map_map,Function.comp_def,Mount.pair,m.placed]

theorem bail_ok (m : Mount) (ok : Extra (m.install backup) cs) :
    Visits (m.install backup) cs (bail m cs) ∧ Paid (m.install backup) (join (bail m cs)) := by
  have h := m.inv.extra ok
  rw [m.reverse_piece] at h
  obtain ⟨_,v,paid⟩ := h
  obtain ⟨path,leg,len⟩ := ten_ok (classify v paid).1
  have travels := m.visits path
  rw [back_word] at travels
  refine ⟨travels,?_⟩
  rw [bail,m.join_eq]
  refine ⟨m.physical leg,?_⟩
  change (m.map _).length=amount (m.map backup.tiles)+2
  rw [Mount.map,List.length_map,len,m.mass]

theorem escape_unique (m : Mount) (choice : m.inv.map cs∈backupWords true)
    (v : Visits (m.install backup) cs parts) (ok : Paid (m.install backup) (join parts)) :
    parts=bail m cs := by
  have visits := m.inv.visits v
  rw [m.reverse_piece] at visits
  have run := m.inv.physical ok.1
  rw [m.reverse_piece,←m.inv.join_eq] at run
  have paid : Paid backup (join (parts.map m.inv.map)) := by
    refine ⟨run,?_⟩
    rw [m.inv.join_eq,Mount.map,List.length_map,ok.2]
    change amount (m.map backup.tiles)+2=_
    rw [m.mass]
  have eq := (classify visits paid).2 choice
  rw [bail,←eq,List.map_map]
  have e : m.map ∘ m.inv.map=id := funext (back_word m)
  simp [e]

#print axioms exact_words
#print axioms bail_ok
#print axioms escape_unique



end Guard
end MDVisit
