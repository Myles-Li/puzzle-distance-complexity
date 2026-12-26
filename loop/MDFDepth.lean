-- SPDX-License-Identifier: MIT
-- 主线下至多递归三层，空的变量子程序也合法。
import MDFInstall
namespace MDFlow.Schema
open DirectedTRVB Port
variable {V C : Type} (S : Schema V C) [DecidableEq V] [DecidableEq C]

theorem leaf_depth (c : C) (n : Nat) :
    Depth S.program n (S.program.code (some (.inr (c,true)))) := by
  have h0 : ∀ i, i∈S.program.code (some (.inr (c,true))) → ∃ c b, i=clock c b := by
    intro i m
    cases i with
    | clock d b => exact ⟨d,b,rfl⟩
    | back _ => exact False.elim (S.return_absent _ _ m)
    | tap t b =>
      rw [S.tap_code] at m
      cases t with
      | inl v => simp [home] at m
      | inr q =>
        obtain ⟨d,z⟩ := q
        cases z <;> cases b <;> simp [home] at m
  cases n with
  | zero => exact h0
  | succ n => exact fun i m => Or.inl (h0 i m)

theorem first_depth (c : C) :
    Depth S.program 1 (S.program.code (some (.inr (c,false)))) := by
  intro i m
  cases i with
  | clock d b => exact Or.inl ⟨d,b,rfl⟩
  | back _ => exact False.elim (S.return_absent _ _ m)
  | tap t b =>
    rw [S.tap_code] at m
    cases t with
    | inl _ => simp [home] at m
    | inr q =>
      obtain ⟨d,z⟩ := q
      cases z with
      | false => simp [home] at m
      | true => exact Or.inr ⟨_,_,rfl,S.leaf_depth d 0⟩

theorem var_depth (v : V) :
    Depth S.program 2 (S.program.code (some (.inl v))) := by
  intro i m
  cases i with
  | clock d b => exact Or.inl ⟨d,b,rfl⟩
  | back _ => exact False.elim (S.return_absent _ _ m)
  | tap t b =>
    rw [S.tap_code] at m
    cases t with
    | inl _ => simp [home] at m
    | inr q =>
      obtain ⟨d,z⟩ := q
      cases z with
      | false => exact Or.inr ⟨_,_,rfl,S.first_depth d⟩
      | true => exact Or.inr ⟨_,_,rfl,S.leaf_depth d 1⟩

theorem root_depth : Depth S.program 3 S.root := by
  intro i m
  simp only [root,mem_plus,S.mem_staff,S.mem_mid] at m
  rcases m with (⟨v,rfl⟩|⟨c,rfl⟩)|⟨v,rfl⟩
  · exact Or.inr ⟨_,_,rfl,S.var_depth v⟩
  · exact Or.inl ⟨_,_,rfl⟩
  · exact Or.inr ⟨_,_,rfl,S.var_depth v⟩

variable (ρ : Gate V C → Bool)

def word := emit S.program ρ 3 S.root
def track (b : Bool) := emit S.program ρ 3 (S.staff b)
def middle := emit S.program ρ 3 S.mid

theorem whole : Expansion S.program ρ S.root (S.word ρ) := S.root_depth.run ρ
theorem visits (b : Bool) : Expansion S.program ρ (S.staff b) (S.track ρ b) := by
  apply Depth.run (n:=3)
  intro i h
  obtain ⟨v,rfl⟩ := S.mem_staff.mp h
  exact Or.inr ⟨_,_,rfl,S.var_depth v⟩
theorem ticks : Expansion S.program ρ S.mid (S.middle ρ) := by
  apply Depth.run (n:=3)
  intro i h
  obtain ⟨c,rfl⟩ := S.mem_mid.mp h
  exact Or.inl ⟨_,_,rfl⟩

theorem word_split :
    S.word ρ=(S.track ρ false ++ S.middle ρ) ++ S.track ρ true := by
  unfold word root track middle
  rw [emit_cat,emit_cat]
theorem route : Route S.net.wire ρ (S.word ρ) := (S.whole ρ).route S.partition

#print axioms route
end MDFlow.Schema
