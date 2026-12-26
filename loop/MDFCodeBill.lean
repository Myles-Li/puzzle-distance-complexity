-- SPDX-License-Identifier: MIT
-- 构造主程序、全部候选子句端口与某一调用门的程序片段。
import MDFEnumerate
namespace MDBudget.Input
open MDFlow MDFlow.Input Port DirectedTRVB
set_option synthInstance.maxSize 2000

def rootB (cs : Raw) : Bill (List (Pin cs)) :=
  let x := varsB cs
  let y := clocksB cs
  let a := mapB (fun v => tap (.inl v) false) x.val
  let b := mapB (fun c => clock c (!(Triple.polarity c))) y.val
  let z := mapB (fun v => tap (.inl v) true) x.val
  let l := append a.val b.val
  let r := append l.val z.val
  ⟨r.val,x.time+y.time+a.time+b.time+z.time+l.time+r.time+1⟩

theorem root_ok {cs : Raw} (h : Three cs) :
    (rootB cs).val=(S cs).root ∧
    (rootB cs).time≤enumCost cs.length ∧
    (rootB cs).val.length≤19*cs.length+9 := by
  obtain ⟨a,b⟩ := vars_ok h
  obtain ⟨u,v⟩ := clocks_ok h
  have r : (S cs).tests.seq.length≤7*cs.length+3 := (linear h).2.1
  have s := names_size h
  dsimp only [rootB]
  simp only [a,u,(append_ok _ _).1,(append_ok _ _).2,(map_ok _ _).1,(map_ok _ _).2,
    List.length_map,List.length_append,varsLen,enumCost]
  exact ⟨rfl,by omega,by omega⟩

def extraB (cs : Raw) (c : C cs) : List (Pin cs) :=
  [tap (.inr (c,false)) false,tap (.inr (c,false)) true,
   tap (.inr (c,true)) false,tap (.inr (c,true)) true,clock c (Triple.polarity c)]

def poolB (cs : Raw) : Bill (List (Pin cs)) :=
  (clocksB cs).bind (collect (fun c => .one (extraB cs c)))

theorem pool_ok {cs : Raw} (h : Three cs) :
    (poolB cs).val=(S cs).pool ∧
    (poolB cs).time≤enumCost cs.length ∧
    (poolB cs).val.length≤35*cs.length+15 := by
  obtain ⟨u,v⟩ := clocks_ok h
  have r : (S cs).tests.seq.length≤7*cs.length+3 := (linear h).2.1
  have z := collect_time (fun c => .one (extraB cs c)) (S cs).tests.seq 6
    (fun _ _ => Nat.le_refl _)
  have a : (S cs).pool.length=5*(S cs).tests.seq.length :=
    len_gather (f:=(S cs).extra) _ (fun _ => rfl)
  dsimp only [poolB,Bill.bind,enumCost]
  rw [u,collect_val]
  refine ⟨rfl,?_,a ▸ by omega⟩
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add v z) (Nat.le_refl 1)) ?_
  omega

def codeB (cs : Raw) : Option (T cs) → Bill (List (Pin cs))
  | none => rootB cs
  | some t => (poolB cs).bind (keep (belongs cs t))

def codeCost (m : Nat) := enumCost m+(16*m+8)*(35*m+15)+2
def codeLen (m : Nat) := 35*m+15

theorem code_ok {cs : Raw} (h : Three cs) (k : Option (T cs)) :
    (codeB cs k).val=(S cs).program.code k ∧
    (codeB cs k).time≤codeCost cs.length ∧
    (codeB cs k).val.length≤codeLen cs.length := by
  cases k with
  | none =>
    obtain ⟨a,b,c⟩ := root_ok h
    dsimp only [codeB,codeCost,codeLen]
    exact ⟨a,Nat.le_trans b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)),by omega⟩
  | some t =>
    obtain ⟨a,b,c⟩ := pool_ok h
    obtain ⟨d,e⟩ := keep_time (belongs cs t) (poolB cs).val (literalCost cs+2)
      (fun p => (belongs_ok cs t p).2)
    have w : literalCost cs+2+1≤16*cs.length+8 := by
      have s := names_size h
      rw [literalCost,wordCost]
      omega
    have g := Nat.mul_le_mul w c
    rw [codeB,codeCost,codeLen]
    dsimp only [Bill.bind]
    refine ⟨?_,by omega,by omega⟩
    rw [a,keep_val]
    have f : (fun p => (belongs cs t p).val)=
        (fun p => decide ((S cs).home (some p)=some t)) := funext fun p => (belongs_ok cs t p).1
    rw [f]
    rfl

#print axioms code_ok
end MDBudget.Input
