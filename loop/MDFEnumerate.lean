-- SPDX-License-Identifier: MIT
-- 对原子、正负测试和全部调用门建表。平方项来自逐次扩大 Fin 枚举。
import MDFHomeBill
import MDFLists
namespace MDBudget.Input
open MDFlow MDFlow.Input

def square (m : Nat) := (3*m+1)*(3*m+1)
def enumCost (m : Nat) := 3*square m+200*m+100

def atomCount (cs : Raw) : Bill Nat :=
  let x := total cs
  ⟨x.val+1,x.time+1⟩

theorem atomCount_eq (cs : Raw) : (atomCount cs).val=(names cs).length+1 :=
  congrArg Nat.succ (total_ok cs).1

def atomsB (cs : Raw) := finiteWith (atomCount cs) (atomCount_eq cs)
def rowsB (cs : Raw) := optionalB (finiteWith (size cs) (size_ok cs).1)
def signedB (cs : Raw) := doubleB (atomsB cs)
def varsB (cs : Raw) := optionalB (signedB cs)
def clocksB (cs : Raw) := unionB (rowsB cs) (signedB cs)
def tapsB (cs : Raw) := unionB (varsB cs) (doubleB (clocksB cs))

theorem atoms_ok {cs : Raw} (h : Three cs) :
    (atomsB cs).val=(triple cs).atoms.seq ∧
    (atomsB cs).time≤square cs.length+18*cs.length+7 := by
  obtain ⟨a,b⟩ := finiteWith_ok (atomCount cs) (atomCount_eq cs)
  have s := names_size h
  have t : ((names cs).length+1)*((names cs).length+1)≤(3*cs.length+1)*(3*cs.length+1) :=
    Nat.mul_le_mul (Nat.succ_le_succ s) (Nat.succ_le_succ s)
  refine ⟨a,?_⟩
  rw [atomsB,b,atomCount,square]
  dsimp only
  rw [(total_ok cs).2]
  omega

theorem rows_ok (cs : Raw) :
    (rowsB cs).val=(triple cs).clauses.seq ∧
    (rowsB cs).time≤square cs.length+4*cs.length+5 := by
  obtain ⟨a,b⟩ := finiteWith_ok (size cs) (size_ok cs).1
  obtain ⟨u,v⟩ := optional_ok _ _ a
  have s : cs.length≤3*cs.length+1 := by omega
  have t := Nat.mul_le_mul s s
  rw [rowsB,v,finite_size,b,(size_ok cs).2,square]
  exact ⟨u,by omega⟩

theorem atomLen (cs : Raw) : (triple cs).atoms.seq.length=(names cs).length+1 :=
  finite_size _

theorem rowLen (cs : Raw) : (triple cs).clauses.seq.length=cs.length+1 := by
  change (optional (finite cs.length)).seq.length=_
  rw [optional_size,finite_size]

theorem varsLen (cs : Raw) : (S cs).vars.seq.length=2*(names cs).length+3 := by
  change (optional (double (triple cs).atoms)).seq.length=_
  rw [optional_size,double_size,atomLen]
  omega

theorem signed_ok {cs : Raw} (h : Three cs) :
    (signedB cs).val=(double (triple cs).atoms).seq ∧
    (signedB cs).time≤square cs.length+33*cs.length+14 := by
  obtain ⟨a,b⟩ := atoms_ok h
  obtain ⟨u,v⟩ := double_ok _ _ a
  rw [atomLen] at v
  have s := names_size h
  rw [signedB]
  exact ⟨u,by omega⟩

theorem vars_ok {cs : Raw} (h : Three cs) :
    (varsB cs).val=(S cs).vars.seq ∧
    (varsB cs).time≤square cs.length+45*cs.length+20 := by
  obtain ⟨a,b⟩ := signed_ok h
  obtain ⟨u,v⟩ := optional_ok _ _ a
  rw [double_size,atomLen] at v
  have s := names_size h
  rw [varsB]
  exact ⟨u,by omega⟩

theorem clocks_ok {cs : Raw} (h : Three cs) :
    (clocksB cs).val=(S cs).tests.seq ∧
    (clocksB cs).time≤2*square cs.length+52*cs.length+30 := by
  obtain ⟨a,b⟩ := rows_ok cs
  obtain ⟨j,k⟩ := signed_ok h
  obtain ⟨u,v⟩ := union_ok _ _ _ _ a j
  rw [rowLen,double_size,atomLen] at v
  have s := names_size h
  rw [clocksB]
  exact ⟨u,by omega⟩

theorem taps_ok {cs : Raw} (h : Three cs) :
    (tapsB cs).val=(S cs).taps.seq ∧
    (tapsB cs).time≤enumCost cs.length := by
  obtain ⟨a,b⟩ := vars_ok h
  obtain ⟨j,k⟩ := clocks_ok h
  obtain ⟨w,z⟩ := double_ok _ _ j
  obtain ⟨u,v⟩ := union_ok _ _ _ _ a w
  have r : (S cs).tests.seq.length≤7*cs.length+3 := (linear h).2.1
  rw [varsLen,double_size] at v
  have s := names_size h
  rw [tapsB,enumCost]
  exact ⟨u,by omega⟩

#print axioms taps_ok
end MDBudget.Input
