-- SPDX-License-Identifier: MIT
-- 主圈切在 D，副圈切在 X。F→D 暂存 D 牌，末尾 C→F 将它送往 C。
-- 空格尚在底行 P 时，P 不是实际数字牌，单列此前提。
import PayerNet
open ClearRows
namespace Geo.Payer
open Nest
variable {n k : Nat} (z : Space n k) (i : Fin k) {v : XY}

def linesIn (n : Nat) (i : Fin k) :=
  compose (line (floorAt n i.val) (entry n i.val)) (line (entry n i.val) (below n i.val))
def linesOut (n : Nat) (i : Fin k) :=
  compose (line (near n i.val) (entry n i.val)) (line (entry n i.val) (floorAt n i.val))
def circles (z : Space n k) (i : Fin k) :=
  compose ((primary z).cut (below n i.val)) ((secondary z).cut (cross n i.val))
def slip (z : Space n k) (i : Fin k) :=
  compose (linesIn n i) (compose (circles z i) (linesOut n i))

theorem pa (n : Nat) (i : Fin k) : Adj (floorAt n i.val) (entry n i.val) := by
  simp [Adj,entry,floorAt]
theorem ab (n : Nat) (i : Fin k) : Adj (entry n i.val) (below n i.val) := by
  simp [Adj,entry,below] <;> omega
theorem ca (n : Nat) (i : Fin k) : Adj (near n i.val) (entry n i.val) := by
  simp [Adj,entry,near] <;> omega
theorem ap (n : Nat) (i : Fin k) : Adj (entry n i.val) (floorAt n i.val) := by
  simp [Adj,entry,floorAt]

theorem sound_in (z : Space n k) (i : Fin k) :
    Sound n (floorAt n i.val) (below n i.val) (linesIn n i) := by
  apply Sound.join (b:=entry n i.val)
  · exact sound_step (z.fit (port_area n i)) (pa n i)
  exact sound_step (z.fit (by simp only [area,below];omega)) (ab n i)

theorem sound_circles :
    Sound n (below n i.val) (near n i.val) (circles z i) := by
  obtain ⟨ha,a,b⟩ := first_port z i
  obtain ⟨hc,c,d⟩ := second_port z i
  apply Sound.join (b:=cross n i.val)
  · have h := @Ring.sound_cut n (primary z) _ ha
    rwa [a,b] at h
  have h := @Ring.sound_cut n (secondary z) _ hc
  rwa [c,d] at h

theorem sound_out (z : Space n k) (i : Fin k) :
    Sound n (near n i.val) (floorAt n i.val) (linesOut n i) := by
  apply Sound.join (b:=entry n i.val)
  · exact sound_step (z.fit (port_area n i)) (ca n i)
  have b := z.bottom i
  exact @sound_step n _ _ (by simp [InBoard,floorAt];omega) (ap n i)

theorem in_moves :
    linesIn n i (entry n i.val)=⟨floorAt n i.val,1⟩ ∧
    linesIn n i (below n i.val)=⟨entry n i.val,1⟩ := by
  have ap : floorAt n i.val≠below n i.val := by simp [floorAt,below]
  have da : below n i.val≠entry n i.val := by simp [below,entry] <;> omega
  simp [linesIn,compose,line_adj (pa n i),line_adj (ab n i),ap,da]

theorem out_moves :
    linesOut n i (floorAt n i.val)=⟨entry n i.val,1⟩ ∧
    linesOut n i (entry n i.val)=⟨near n i.val,1⟩ := by
  have fa : floorAt n i.val≠entry n i.val := by simp [entry,floorAt];omega
  have cf : near n i.val≠floorAt n i.val := by simp [near,floorAt];omega
  simp [linesOut,compose,line_adj (ca n i),line_adj (ap n i),fa,cf]

theorem branch (off : v≠below n i.val) : circles z i v=net z v := by
  obtain ⟨ha,left,right⟩ := first_port z i
  have skip : ((primary z).spin v).pos≠cross n i.val := by
    rw [← right]
    exact (primary z).missing ha (by rwa [left])
  simp only [circles,net,compose,Ring.cut,if_neg off,if_neg skip]

theorem away_floor (n : Nat) (i : Fin k) : ¬area n k (floorAt n i.val) := by
  simp [area,floorAt]

theorem slip_moves (ne : v≠floorAt n i.val) :
    slip z i v=if v=entry n i.val then ⟨v,2⟩ else net z v := by
  have drop : floorAt n i.val≠below n i.val := by simp [floorAt,below]
  have fa : entry n i.val≠below n i.val := by simp [entry,below] <;> omega
  by_cases isF : v=entry n i.val
  · subst v
    have rest := branch z i drop
    rw [net_out z (away_floor n i)] at rest
    simp only [slip,compose,(in_moves i).1,rest,(out_moves i).1,if_true]
  rw [if_neg isF]
  by_cases isD : v=below n i.val
  · subst v
    have rest := branch z i fa
    rw [net_fixes z i] at rest
    simp only [slip,compose,(in_moves i).2,rest,(out_moves i).2,net_moves z i]
  have idle : linesIn n i v=⟨v,0⟩ := by
    simp [linesIn,compose,line_adj (pa n i),line_adj (ab n i),isF,isD]
  have outE : (net z v).pos≠entry n i.val := by
    rcases (primary z).move v with h1|h1
    · rcases (secondary z).move v with h2|h2
      · simpa only [net,compose,h1,h2] using isF
      simp only [net,compose,h1]
      exact fun eq => skips2 z i (eq ▸ h2.2.1)
    rcases (secondary z).move ((primary z).spin v).pos with h2|h2
    · simp only [net,compose,h2]
      exact fun eq => skips1 z i (eq ▸ h1.2.1)
    exact fun eq => skips2 z i (eq ▸ h2.2.1)
  have outP : (net z v).pos≠floorAt n i.val := by
    by_cases h : area n k v
    · exact fun eq => away_floor n i (eq ▸ net_in z h)
    rw [net_out z h]
    exact ne
  rw [slip,idle_before idle]
  apply Eq.trans _ (branch z i isD)
  apply idle_after
  rw [branch z i isD]
  simp [linesOut,compose,line_adj (ca n i),line_adj (ap n i),outE,outP]

#print axioms sound_in
#print axioms sound_circles
#print axioms sound_out
#print axioms slip_moves
end Geo.Payer
