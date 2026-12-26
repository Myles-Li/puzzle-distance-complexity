-- SPDX-License-Identifier: MIT
-- 自适应分支的完整真值表证书。一个槽位装一组尺寸和精确阈值，零为闲槽。
import SizeSparse
set_option maxHeartbeats 750000
namespace SizeGate.Adaptive
open Threshold Mode
abbrev Table := List (Nat × Nat)
variable {D : Nat → Nat} {L p c n k z : Nat} {T : Table}

def base (L p : Nat) := (p+1)*(L+1)+1
def slots (L p c : Nat) := (base L p)^c
def digit (p n k : Nat) := (k+(p+1)*n)+1
def code (L p : Nat) : Table → Nat
  | [] => 0
  | (n,k)::t => digit p n k+base L p*code L p t

def table (L p : Nat) : Nat → Nat → Table
  | 0,_ => []
  | d+1,x =>
    let a := x%base L p
    let rest := table L p d (x/base L p)
    if a=0 then rest else ((a-1)/(p+1),(a-1)%(p+1))::rest

def Fits (L p : Nat) (T : Table) := ∀ y∈T, y.1≤L ∧ y.2≤p
def Honest (D : Nat → Nat) (T : Table) := ∀ y∈T, D y.1=y.2
def get : Table → Nat → Option Nat
  | [],_ => none
  | (m,k)::t,n => if m=n then some k else get t n

theorem honest_get (ok : Honest D T) (h : get T n=some k) : D n=k := by
  induction T with
  | nil => contradiction
  | cons y t ih =>
    obtain ⟨m,l⟩ := y
    simp only [get] at h
    split at h
    · rename_i mn
      subst m
      exact (ok (n,l) (List.mem_cons.mpr (Or.inl rfl))).trans (Option.some.inj h)
    exact ih (fun y hy => ok _ (List.mem_cons.mpr (Or.inr hy))) h

theorem digit_small (hn : n≤L) (hk : k≤p) : digit p n k<base L p := by
  unfold digit base
  have h := Nat.mul_le_mul_left (p+1) hn
  rw [Nat.mul_succ]; omega

theorem slots_pos (L p c : Nat) : 0<slots L p c :=
  Nat.pow_pos (Nat.succ_pos _)

theorem code_small (fit : Fits L p T) (len : T.length≤c) : code L p T<slots L p c := by
  induction c generalizing T with
  | zero =>
    have te := List.length_eq_zero.mp (by omega : T.length=0)
    subst T; exact slots_pos _ _ _
  | succ c ih =>
    cases T with
    | nil => exact slots_pos _ _ _
    | cons y t =>
      obtain ⟨n,k⟩ := y
      obtain ⟨hn,hk⟩ := fit (n,k) (by simp)
      have lo : digit p n k<base L p := digit_small hn hk
      have tail := ih (T:=t) (fun y hy => fit y (by simp [hy])) (by simpa using len)
      have g := Nat.mul_le_mul_left (base L p) tail
      change base L p*(code L p t+1)≤_ at g
      rw [Nat.mul_succ] at g
      change digit p n k+base L p*code L p t < base L p^(c+1)
      rw [Nat.pow_succ,Nat.mul_comm (base L p ^ c) (base L p)]
      change digit p n k+base L p*code L p t < base L p*slots L p c
      omega

theorem table_nil (L p c : Nat) : table L p c 0=[] := by
  induction c with
  | zero => rfl
  | succ c ih => simp [table,ih]

theorem table_code (fit : Fits L p T) (len : T.length≤c) :
    table L p c (code L p T)=T := by
  induction c generalizing T with
  | zero =>
    have te := List.length_eq_zero.mp (by omega : T.length=0)
    subst T; rfl
  | succ c ih =>
    cases T with
    | nil => exact table_nil _ _ _
    | cons y t =>
      obtain ⟨n,k⟩ := y
      obtain ⟨hn,hk⟩ := fit (n,k) (by simp)
      have lo : digit p n k<base L p := digit_small hn hk
      have tail := ih (T:=t) (fun y hy => fit y (by simp [hy])) (by simpa using len)
      have bp : 0<base L p := Nat.succ_pos _
      rw [code,table]
      simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo,Nat.add_mul_div_left _ _ bp,
        Nat.div_eq_of_lt lo,Nat.zero_add,tail]
      change k≤p at hk
      simp [digit,Nat.add_mul_mod_self_left,Nat.add_mul_div_left,
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk),Nat.div_eq_of_lt (Nat.lt_succ_of_le hk)]

theorem table_len (L p c z : Nat) : (table L p c z).length≤c := by
  induction c generalizing z with
  | zero => exact Nat.zero_le _
  | succ c ih =>
    have g := ih (z/base L p)
    simp only [table]
    split
    · exact Nat.le_succ_of_le g
    exact Nat.succ_le_succ g

def own (D : Nat → Nat) (ns : List Nat) : Table := ns.map (fun n => (n,D n))
theorem own_ok (D : Nat → Nat) (ns : List Nat) : Honest D (own D ns) := by
  intro y hy
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hy
  rfl
theorem own_get {ns : List Nat} (h : n∈ns) : get (own D ns) n=some (D n) := by
  induction ns with
  | nil => contradiction
  | cons m t ih =>
    simp only [own,List.map_cons,get]
    split
    · rename_i e; rw [e]
    rename_i ne
    exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))

theorem true_key {ns : List Nat} (h : ns.length≤c)
    (lim : ∀ n∈ns, n≤L ∧ D n≤p) :
    ∃ z, z<slots L p c ∧ Honest D (table L p c z) ∧
      ∀ n∈ns, get (table L p c z) n=some (D n) := by
  have e : Fits L p (own D ns) := by
    intro y hy
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hy
    exact lim _ hn
  have gl : (own D ns).length≤c := by simpa [own] using h
  refine ⟨_,code_small e gl,?_⟩
  rw [table_code e gl]
  exact ⟨own_ok _ _,fun _ h => own_get h⟩

end SizeGate.Adaptive
#print axioms SizeGate.Adaptive.true_key
#print axioms SizeGate.Adaptive.table_len
