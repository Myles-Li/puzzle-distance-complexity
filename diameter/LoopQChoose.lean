-- SPDX-License-Identifier: MIT
-- 给定满足赋值时逐句选择第一枚满足的端口，既不调用选择公理，也不搜索其他赋值。
import LoopQNet
namespace LoopLock.Quant
open Network Sparse Family
open SAT (Truth Formula Raw Node Choice Three Port names numbered)
open SAT.Node Network.Pin
set_option maxHeartbeats 900000
variable {q : Nat}

def scan (x : Truth) : List Port → Option Nat
  | [] => none
  | p::ps => if x p.1=p.2 then some p.1 else scan x ps

theorem scan_iff (x : Truth) (ps : List Port) :
    (scan x ps).isSome=true ↔ Hits x ps := by
  induction ps with
  | nil => simp [scan,Hits]
  | cons p ps ih =>
    obtain ⟨i,d⟩ := p
    by_cases e : x i=d <;> simp [scan,e,hits_cons,ih]

theorem scan_mem (x : Truth) (ps : List Port) (h : Hits x ps) :
    ((scan x ps).getD 0,x ((scan x ps).getD 0)) ∈ ps := by
  induction ps with
  | nil => simp [Hits] at h
  | cons p ps ih =>
    obtain ⟨i,d⟩ := p
    by_cases e : x i=d
    · simp [scan,e]
    simp only [scan,e,if_false]
    exact List.mem_cons_of_mem _ (ih (((hits_cons _ _ _ _).mp h).resolve_left e))

def coded (z : Raw) (val : Int → Bool) : Truth :=
  fun i => ((names z).get? i).map val |>.getD false

theorem coded_hits (z : Raw) {val : Int → Bool} (h : Valid z val) (j : Nat) (hj : j<z.length) :
    Hits (coded z val) (numbered z j) := by
  obtain ⟨c,e⟩ := some_at (xs:=z) hj
  obtain ⟨p,m,t⟩ := h _ (SAT.get_mem e)
  have u := SAT.occurs (SAT.get_mem e) m
  refine ⟨index p.1 (names z),?_⟩
  rw [numbered,e]
  exact List.mem_map.mpr ⟨p,m,by simp [SAT.number,coded,at_index u,t]⟩

def stretch (z : Raw) (x : Truth) : Truth := fun i =>
  if i<(names z).length then x i else if i=slack z then false
  else !(scan x (fstPort (numbered z (i-(names z).length)))).isSome

theorem stretch_old (z : Raw) (x : Truth) (i : Nat) (hi : i<(names z).length) :
    stretch z x i=x i := by simp [stretch,hi]

theorem stretch_ok (z : Raw) (x : Truth)
    (h : ∀ j, j<z.length → Hits x (numbered z j)) (j : Nat) (hj : j<2*z.length+1) :
    Hits (stretch z x) (protectedC z j) := by
  have off : stretch z x (slack z)=false := by
    have ne : ¬slack z<(names z).length := by unfold slack; omega
    simp [stretch,ne]
  have auxv : ∀ j, j<z.length → stretch z x (aux z j)=
      (!(scan x (fstPort (numbered z j))).isSome) := by
    intro k hk
    have ne : ¬aux z k<(names z).length := by unfold aux; omega
    have nt : aux z k≠slack z := by unfold aux slack; omega
    have eq : aux z k-(names z).length=k := by unfold aux; omega
    simp [stretch,ne,nt,eq]
  by_cases l : j<z.length
  · rw [left_at l,leftC,hits_cons,hits_cons,auxv j l]
    cases e : (scan x (fstPort (numbered z j))).isSome with
    | false => exact .inr (.inl rfl)
    | true => exact .inr (.inr (hits_transfer (parts_limited _ _).1
        (stretch_old z x) ((scan_iff x _).mp e)))
  by_cases r : j<2*z.length
  · let k := j-z.length
    have b : k<z.length := by dsimp only [k]; omega
    have eq : j=z.length+k := by dsimp only [k]; omega
    rw [eq,right_at b,rightC,hits_cons,auxv k b]
    rcases (hits_split _ _).mp (h k b) with ok|ok
    · rw [(scan_iff x _).mpr ok]
      exact .inl rfl
    exact .inr (hits_transfer (parts_limited _ _).2 (stretch_old z x) ok)
  rw [show j=2*z.length by omega,last_at,hits_cons]
  exact .inl off

def answers (z : Raw) (val : Int → Bool) := stretch z (coded z val)
def choices (z : Raw) (val : Int → Bool) : Choice :=
  fun j => (scan (answers z val) (protectedC z j)).getD 0

theorem choices_ok (z : Raw) {val : Int → Bool} (h : Valid z val) :
    allowed (protect z) (answers z val) (choices z val) ∧
      ∀ j, j<(protect z).clauses → choices z val j<(protect z).vars := by
  have e (j : Nat) (hj : j<(protect z).clauses) :
      (choices z val j,answers z val (choices z val j))∈protectedC z j :=
    scan_mem (answers z val) _ (stretch_ok z _ (coded_hits z h) j hj)
  exact ⟨fun j hj _ => by simpa [protect] using e j hj,
    fun j hj => protected_limited _ _ _ (e j hj)⟩

theorem answers_read (cs : Raw) (x : Fin q → Bool) {v : Int → Bool}
    (agree : ∀ i : Fin q, v i.val=x i) : agrees cs x (answers (padded cs q) v) := by
  intro i
  rw [answers,stretch_old _ _ _ (key_lt cs i)]
  simp [coded,key,at_index (has_key cs i),agree]

end LoopLock.Quant
#print axioms LoopLock.Quant.choices
#print axioms LoopLock.Quant.choices_ok
#print axioms LoopLock.Quant.answers_read

