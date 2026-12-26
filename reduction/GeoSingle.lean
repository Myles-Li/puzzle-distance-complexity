-- SPDX-License-Identifier: MIT
import GeoPatch
import GeoGate

/-! 将六步回路从第一步处分开，在接合前单独标出有离位经历的数字。 -/
namespace Geo
namespace Patch
open ClearRows Nest
variable {n q : Nat} {v : XY}

/-- 空格标记只在虚拟位置上使用。实盘中的数字从来不在该段空格起点。 -/
def normalized (a b : XY) (f : Flow) : Flow :=
  fun x => if x=a then ⟨b,0⟩ else f x

theorem normalize_sound {a b : XY} {f : Flow} (h : Sound n a b f) :
    Sound n a b (normalized a b f) := by
  intro T l clean all x ok blank
  obtain ⟨y,hy,stop,map,path⟩ := h l clean all x ok blank
  have eq (i : T) : normalized a b f (x.1 i)=f (x.1 i) := by
    rw [normalized,if_neg]
    rw [←blank]
    exact ok.1.apart _
  refine ⟨y,hy,stop,fun i => by rw [eq]; exact map i,?_⟩
  simp only [eq]
  exact path

def five (n : Nat) :=
  compose (step (cut n) (tr n)) (compose (step (tr n) (tl n))
    (compose (step (tl n) (bl n)) (compose (step (bl n) (cut n)) (step (cut n) (n,n)))))

def depart (n : Nat) := normalized (n,n) (cut n) (step (n,n) (cut n))
def resume (n : Nat) := normalized (cut n) (n,n) (five n)

theorem depart_sound (size : 6≤n) : Sound n (n,n) (cut n) (depart n) := by
  apply normalize_sound
  apply step_ok <;> simp [InBoard,Adj,cut] <;> omega

theorem resume_sound (size : 6≤n) : Sound n (cut n) (n,n) (resume n) := by
  apply normalize_sound
  apply Sound.join (b:=tr n)
  · apply step_ok <;> simp [InBoard,Adj,cut,tr] <;> omega
  apply Sound.join (b:=tl n)
  · apply step_ok <;> simp [InBoard,Adj,tr,tl] <;> omega
  apply Sound.join (b:=bl n)
  · apply step_ok <;> simp [InBoard,Adj,tl,bl] <;> omega
  apply Sound.join (b:=cut n)
  all_goals apply step_ok <;> simp [InBoard,Adj,bl,cut] <;> omega

theorem depart_away (n : Nat) : (depart n (cut n)).pos≠cut n := by
  have diff : cut n≠((n:Int),(n:Int)) := by simp [cut]; omega
  simp [depart,normalized,diff,step,Ne.symm diff]

theorem depart_resume (n : Nat) : compose (depart n) (resume n)=kick n := by
  funext x
  by_cases h : x=((n:Int),(n:Int))
  · subst x
    simp [depart,resume,normalized,kick,compose]
  have ne : (step (n,n) (cut n) x).pos ≠ cut n := by
    unfold step
    split
    · simp [cut]; omega
    exact ‹¬ x=cut n›
  change compose _ _ x=if x=((n:Int),(n:Int)) then ⟨x,0⟩ else
    compose (step (n,n) (cut n)) (five n) x
  simp only [depart,resume,compose,normalized,if_neg h,if_neg ne]


def send (n q : Nat) (v : XY) := (compose (kick n) (start n (edge q)) v).pos

theorem send_in (size : 6≤n) (room : edge q≤n) (h : zone n v) :
    send n q v=(kick n v).pos := by
  rw [send,idle_after (start_off size room (kick_in size h).1)]

theorem cut_zone (n : Nat) : zone n (cut n) := zone_iff.mpr (.inl rfl)

theorem advance (size : 6≤n) (room : edge q<(n:Int)-2) (v : XY) :
    let f := compose (depart n) (compose (resume n) (start n (edge q)))
    (f v).pos=send n q v ∧
      (f v).cost=md v (send n q v)+(if v=cut n then 2 else 0) ∧
      (send n q v=v ∨ (edge q≤v.1 ∧ edge q<(send n q v).1)) := by
  rw [←compose_assoc,depart_resume]
  refine ⟨rfl,?_⟩
  by_cases h : zone n v
  · obtain ⟨in',price⟩ := kick_in size h
    rw [idle_after (start_off size (by omega) in'),send_in size (by omega) h]
    exact ⟨price,Or.inr (by unfold zone at h in'; omega)⟩
  have off := kick_off size h
  have ne : v≠cut n := fun eq => h (eq.symm ▸ cut_zone n)
  simp only [send,idle_before off,if_neg ne,Nat.add_zero]
  rcases start_split (n:=n) (h:=edge q) (by omega) (by omega) v with idle|⟨row,cost⟩
  · simp [idle,md]
  refine ⟨cost,Or.inr ⟨?_,row⟩⟩
  by_cases lo : edge q≤v.1
  · exact lo
  rw [start_fixed (by omega) (by omega) _ (by omega)] at row
  simp only at row
  omega

def singleGate (two : 2≤q) (fit : 256*q≤n) : Gate n q 1 := by
  have room : edge q<(n:Int)-2 := by unfold edge; omega
  have size : 6≤n := by omega
  have cap : edge q ≤ (n:Int) := by omega
  refine { region := zone n
           fence := rectangle _ _ _ _
           valid := ?_
           send := send n q
           sealed := ?_
           altered := ?_
           port := fun _ => cut n
           legal := fun _ => cut_zone n
           unique := ?_
           fixed := ?_
           motion := ?_ }
  · intro v h
    unfold zone at h
    refine ⟨by unfold InBoard; omega,?_,by omega⟩
    intro bad
    rw [bad] at h
    simp only at h
    omega
  · intro v h
    rw [send_in size cap h]
    exact (kick_in size h).1
  · obtain ⟨v,h,moved⟩ := kick_change size
    exact ⟨v,h,by rwa [send_in size cap h]⟩
  · intro i j _
    exact Fin.ext (by omega)
  · intro _
    rw [send_in size cap (cut_zone n),(kick_table n).1]
  intro _
  refine ⟨cut n,depart n,compose (resume n) (start n (edge q)),depart_sound size,?_,
    depart_away n,advance size room⟩
  apply Sound.join (b:=(n,n))
  · exact @resume_sound n size
  apply sound_start <;> first | assumption | (unfold edge; omega) | omega

#print axioms depart_resume
#print axioms singleGate


end Patch
end Geo
