-- SPDX-License-Identifier: MIT
import MDBPlay
/-!
从唯一输入的按行数字数组生成牌位索引。每个格只写一次，
另行检查正反向一致性以拒绝遗漏、重复、越界或盘面大小不符。
-/
namespace MDBudget.Raster
open MDVisit MDJoin ClearRows Belt.Reversed
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200
variable {n : Nat} {p q : Cell} {a : Array Nat}

abbrev Loc := Array Cell
def pos (n j : Nat) : Cell := (((j/n : Nat):Int)+1,((j%n : Nat):Int)+1)

theorem pos_offset (h : InBoard n p) : pos n (offset n p)=p := by
  have s := offset_ok h
  apply Prod.ext <;> simp only [pos,s.2.1,s.2.2] <;> omega

theorem pos_ok {j : Nat} (b : j<n*n) : InBoard n (pos n j) ∧ offset n (pos n j)=j := by
  have hn : 0<n := by cases n <;> simp at b ⊢ <;> omega
  have r := Nat.div_lt_of_lt_mul b
  have c := Nat.mod_lt j hn
  have x : (((j/n : Nat) : Int)+1-1).toNat=j/n := by rw [Int.add_sub_cancel,Int.toNat_ofNat]
  have y : (((j%n : Nat) : Int)+1-1).toNat=j%n := by rw [Int.add_sub_cancel,Int.toNat_ofNat]
  constructor
  · simp only [InBoard,pos];omega
  simp only [offset,pos,x,y,Nat.div_add_mod]

def get (b : Loc) (m : Nat) := b.getD m (0,0)
def index (n : Nat) (b : Loc) : Normal n := (fun i => get b (i.val+1),get b 0)

def invert (n : Nat) (a : Array Nat) (b : Loc) : List (Fin (n*n)) → Bill Loc
  | [] => ⟨b,1⟩
  | j::js =>
    let r := invert n a (b.setD (a.getD j.val 0) (pos n j.val)) js
    ⟨r.val,r.time+2⟩

theorem invert_ok (n : Nat) (a : Array Nat) (b : Loc) (js : List (Fin (n*n))) :
    (invert n a b js).val.size=b.size ∧
    (invert n a b js).time=2*js.length+1 := by
  induction js generalizing b with
  | nil => simp [invert]
  | cons j js ih =>
    simp only [invert,(ih _).1,(ih _).2,List.length_cons,MDGrid.Tables.write_len,Nat.mul_succ]
    exact ⟨trivial,trivial⟩

variable {X : Normal n}
theorem tile_value (ok : Belt.Solid n X) (state : Packed n X a) (fit : InBoard n p) :
    (a.getD (offset n p) 0=0 ↔ p=X.2) ∧ a.getD (offset n p) 0<n*n := by
  by_cases e : p=X.2
  · have b := (offset_ok fit).1
    rw [e,state.blank]
    exact ⟨iff_of_true rfl rfl,by omega⟩
  obtain ⟨i,h⟩ := ok.2 p fit e
  rw [←h,state.tile]
  exact ⟨iff_of_false (by omega) (ok.1.apart i),by omega⟩

def indices (n : Nat) := Test.interval (n*n) 0 (n*n) (by omega)

theorem ids (n : Nat) :
    (indices n).val=Belt.indices (n*n) ∧ (indices n).time=n*n+1 := by
  obtain ⟨h,k⟩ := Test.interval_ok (n*n) 0 (n*n) (by omega)
  refine ⟨?_,k⟩
  rw [indices,h]
  simp

def refresh (n : Nat) (a : Array Nat) (js : List (Fin (n*n))) : Bill Loc :=
  let r := invert n a (Array.mkArray (n*n) (0,0)) js
  ⟨r.val,r.time+n*n+1⟩

theorem invert_read (full : Belt.Solid n X) (state : Packed n X a)
    (fit : InBoard n p) (m : Nat)
    (sym : ∀ q,InBoard n q → (a.getD (offset n q) 0=m ↔ q=p))
    (b : Loc) (dim : b.size=n*n) (js : List (Fin (n*n)))
    (has : get b m=p ∨ ∃ j,j∈js ∧ j.val=offset n p) :
    get (invert n a b js).val m=p := by
  induction js generalizing b with
  | nil =>
    rcases has with t|⟨j,u,_⟩
    · exact t
    cases u
  | cons j js ih =>
    rw [invert]
    dsimp only
    have c := pos_ok (n:=n) j.isLt
    have w := (tile_value full state c.1).2
    have f := sym _ c.1
    rw [c.2] at w f
    apply ih _ (by rw [MDGrid.Tables.write_len,dim])
    unfold get
    rw [MDGrid.Tables.write_read _ _ _ _ _ (by rw [dim]; exact w)]
    split
    · exact .inl (f.mp (by assumption))
    rename_i ne
    rcases has with t|⟨i,u,e⟩
    · exact .inl t
    rcases List.mem_cons.mp u with rfl|u
    · exact False.elim (ne (f.mpr (by rw [e,pos_offset fit])))
    exact .inr ⟨i,u,e⟩

theorem refresh_ok (full : Belt.Solid n X) (state : Packed n X a) :
    index n (refresh n a (Belt.indices (n*n))).val=X := by
  have vis (p : Cell) (fit : InBoard n p) :
      ∃ j,j∈Belt.indices (n*n) ∧ j.val=offset n p :=
    ⟨⟨_,(offset_ok fit).1⟩,all_indices _,rfl⟩
  apply Prod.ext
  · funext i
    exact invert_read full state (full.1.labeled i) (i.val+1)
      (fun _ g => (locate_ok full state g i).trans eq_comm)
      (Array.mkArray _ _) (Array.size_mkArray _ _) _ (.inr (vis _ (full.1.labeled i)))
  exact invert_read full state full.1.blank 0 (fun _ g => (tile_value full state g).1)
    (Array.mkArray _ _) (Array.size_mkArray _ _) _ (.inr (vis _ full.1.blank))

#print axioms refresh_ok


end MDBudget.Raster
