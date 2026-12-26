-- SPDX-License-Identifier: MIT
-- 原始名字真值表按声明顺序重读，再添上唯一真位。合法见证无任何默认值。
import MDFMoreWrite
import MDFNamedForward
namespace MDBudget.Named
open MDFlow.Short
set_option maxHeartbeats 500000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 5500

abbrev Labels := List (Int × Bool)
variable (s : Form) (h : Well s) (ys : Labels)

def readLabel (i : Name s) := (Bill.seek i.val false ys).val

def label (i : Name s) : Bill (Option (Name s) × Bool) :=
  let u := Bill.seek i.val false ys
  ⟨(some i,u.val),u.time+1⟩

theorem lookup (h : Well s) (x : Name s → Bool) : readLabel s (answer s x)=x := by
  funext i
  have t : i∈(listNames s).val := (atoms s h).every i
  apply Source.seek_agree
  · exact List.mem_map.mpr ⟨i,t,rfl⟩
  intro z m
  obtain ⟨j,_,e⟩ := List.mem_map.mp m
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  have u : j=i := (Prod.mk.inj e).1
  subst j
  exact (Prod.mk.inj e).2.symm

def prepared :=
  let ns := listNames s
  let u := Bill.each (label s ys) ns.val
  Bill.mk ((none,true)::u.val) (ns.time+u.time+1)

theorem prepared_val :
    (prepared s ys).val=Priority.input (source s h).triple (adjoin (readLabel s ys)) := by
  dsimp only [prepared]
  rw [Bill.each_val]
  simp only [Priority.input,CNF.triple,MDFlow.optional,List.map_cons,List.map_map,
    Function.comp_def]
  rfl

theorem prepared_time (h : Well s) (x : Name s → Bool) :
    (prepared s (answer s x)).time≤(s.names.length+3)*s.names.length+2*s.names.length+3 := by
  let xs := answer s x
  have n : (listNames s).val.length=s.names.length := atom_count s h
  have a : xs.length=s.names.length := by dsimp only [xs]; rw [answer,List.length_map,n]
  have k (i : Name s) (_ : i∈(listNames s).val) :
      (label s xs i).time≤s.names.length+2 := by
    have t := Bill.seek_time i.val false xs
    rw [a] at t
    exact Nat.succ_le_succ t
  have b := Bill.each_time _ _ _ k
  rw [n,show s.names.length+2+1=s.names.length+3 by omega] at b
  dsimp only [prepared]
  rw [(names_ok s).2]
  change (Bill.each (label s (answer s x)) (listNames s).val).time≤_ at b
  omega

#print axioms lookup
#print axioms prepared_val
#print axioms prepared_time
end MDBudget.Named
