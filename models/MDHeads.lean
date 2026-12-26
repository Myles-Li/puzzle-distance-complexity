-- SPDX-License-Identifier: MIT
-- 根和每个门的局部布线。入端也从端口向下列出，整线拼接时倒序。
import MDBranch
import MDColumns
namespace MDGrid
open MDFlow MDScene
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def mount : Option (Sum T C) → MDVisit.Mount
  | none => ⟨(0,0),false,false⟩
  | some (.inl t) => ⟨(mid (tapIndex N t),8),false,false⟩
  | some (.inr c) => ⟨(mid (clockIndex N c),8),false,false⟩

def localPort : Pin T C → Bool → Spot
  | none, b => if b then (1,0) else (0,1)
  | some (.tap _ false), b => if b then (-1,0) else (0,-1)
  | some (.tap t true), b => if t=N.guard then (if b then (2,2) else (1,3))
                             else (if b then (2,1) else (1,2))
  | some (.back _), b => if b then (-1,1) else (2,0)
  | some (.clock _ false), b => if b then (1,0) else (-1,0)
  | some (.clock _ true), b => if b then (0,1) else (0,-1)

def nose (i : Pin T C) (b : Bool) : Spot := (mount N (MDGrid.owner i)).atCell (localPort N i b)

def centerCells : Option (Sum T C) → List Spot
  | none => [(0,0),(1,1)]
  | some (.inl t) =>
    ((mount N (some (.inl t))).install (if t=N.guard then MDVisit.backup else MDVisit.tap)).core
  | some (.inr c) => ((mount N (some (.inr c))).install MDVisit.clock).core

def bendY (i : Pin T C) (b : Bool) : Int :=
  match i,b with
  | some (.tap _ true), false => 13
  | _, _ => (nose N i b).2

def fan (i : Pin T C) (b : Bool) : Fan := ⟨nose N i b,bendY N i b,(xpos N i b,31)⟩
def stem (i : Pin T C) (b : Bool) := (fan N i b).stem
def branch (i : Pin T C) (b : Bool) := nose N i b :: (stem N i b ++ [(xpos N i b,31)])

theorem fan_ok (i : Pin T C) (b : Bool) : (fan N i b).Good := by
  rcases i with _ | (⟨t,j⟩|t|⟨c,j⟩)
  all_goals try cases j
  all_goals try cases b
  all_goals simp [fan,Fan.Good,bendY,nose,MDGrid.owner,mount,MDVisit.Mount.atCell,localPort]
  all_goals split <;> decide

theorem branch_chain (i : Pin T C) (b : Bool) :
    chain adj (nose N i b) (stem N i b) (xpos N i b,31) :=
  ((fan N i b).ready (fan_ok N i b)).1

theorem branch_fresh (i : Pin T C) (b : Bool) : Fresh (branch N i b) :=
  ((fan N i b).ready (fan_ok N i b)).2.1

theorem branch_cover {i : Pin T C} {b : Bool} {p : Spot} (m : p∈branch N i b) :
    (fan N i b).covers p :=
  ((fan N i b).ready (fan_ok N i b)).2.2 _ m

def Room (g : Option (Sum T C)) (p : Spot) :=
  0≤p.2 ∧ p.2≤31 ∧
    match g with
    | none => 0≤p.1 ∧ p.1≤17
    | some (.inl t) => mid (tapIndex N t)-51≤p.1 ∧ p.1≤mid (tapIndex N t)+51
    | some (.inr c) => mid (clockIndex N c)-51≤p.1 ∧ p.1≤mid (clockIndex N c)+51

theorem room_fit {g : Option (Sum T C)} {p : Spot} (h : Room N g p) :
    0≤p.1 ∧ p.1<17*(width N:Int) ∧ 0≤p.2 ∧ p.2≤31 := by
  rcases g with _ | (t|c)
  · simp only [Room] at h
    unfold width
    omega
  · have e := tap_lt N t
    simp only [Room,mid] at h
    unfold width gates
    omega
  have e := clock_lt N c
  simp only [Room,mid] at h
  unfold width
  omega

theorem room_only {g h : Option (Sum T C)} {p : Spot} (a : Room N g p) (b : Room N h p) :
    g=h := by
  rcases g with _ | (t|c) <;> rcases h with _ | (u|d)
  all_goals simp only [Room,mid] at a b
  all_goals first | rfl | omega | skip
  · rw [tap_inj N (v:=t) (w:=u) (by omega)]
  · have i := tap_lt N t
    have j := clock_lo N d
    omega
  · have i := tap_lt N u
    have j := clock_lo N c
    omega
  rw [clock_inj N (v:=c) (w:=d) (by omega)]

def tapCode (x y : Int) : Nat :=
  if y≤7 ∨ x≤ -51 then 0 else
  if x≤ -34 ∨ (x<0 ∧ y≤8) then 1 else
  if x<0 then 2 else
  if 51≤x ∨ y≤8 then 6 else
  if 34≤x ∨ (2≤x ∧ y≤10) then 5 else 4

def decodeHead (g : Option (Sum T C)) (p : Spot) : Nat :=
  match g with
  | none => if p.1≤0 then 0 else 1
  | some (.inl t) => tapCode (p.1-mid (tapIndex N t)) p.2
  | some (.inr c) =>
    let x := p.1-mid (clockIndex N c)
    if p.2≤7 ∨ x≤ -34 then 1 else if x<0 then 2 else if x=0 then 3 else 4

def NearBody (g : Option (Sum T C)) (p : Spot) : Prop :=
  match g with
  | none => (p.1=0 ∧ p.2=0) ∨ (p.1=1 ∧ p.2=1)
  | some (.inl t) =>
    let x := p.1-mid (tapIndex N t)
    (0≤x ∧ x≤1 ∧ 8≤p.2 ∧ p.2≤9) ∨ (t=N.guard ∧ x=1 ∧ p.2=10)
  | some (.inr c) =>
    let x := p.1-mid (clockIndex N c)
    (x=0 ∧ p.2=8) ∨ (x=1 ∧ p.2=7)

theorem body_here {g : Option (Sum T C)} {p : Spot} (h : p∈centerCells N g) :
    Room N g p ∧ NearBody N g p := by
  rcases g with _ | (t|c)
  · simp [centerCells] at h
    rcases h with rfl|rfl <;> simp [Room,NearBody]
  · by_cases e : t=N.guard
    all_goals
      simp [centerCells,e,mount,MDVisit.Mount.install,MDVisit.tap,MDVisit.backup,MDVisit.Mount.atCell] at h
      repeat' rcases h with rfl|h
    all_goals try subst p
    all_goals simp [NearBody,Room,e] <;> omega
  simp [centerCells,mount,MDVisit.Mount.install,MDVisit.clock,MDVisit.Mount.atCell] at h
  rcases h with rfl|rfl <;> simp [Room,NearBody] <;> omega


set_option maxHeartbeats 2000000 in
theorem cable_here {i : Pin T C} {b : Bool} {p : Spot} (h : p∈branch N i b) :
    Room N (MDGrid.owner i) p ∧ ¬NearBody N (MDGrid.owner i) p ∧
      decodeHead N (MDGrid.owner i) p=slot i b := by
  have m := branch_cover N h
  clear h
  rcases i with _ | (⟨t,j⟩|t|⟨c,j⟩)
  all_goals try cases j
  all_goals cases b
  all_goals try by_cases e : t=N.guard
  all_goals
    simp [fan,Fan.covers,bendY,nose,MDGrid.owner,mount,MDVisit.Mount.atCell,localPort,
      Room,NearBody,decodeHead,tapCode,tap_x,clock_x,back_x,root_x,slot, *] at m ⊢
    repeat' first | split | constructor | intro
    all_goals omega

theorem owner_slot {i j : Pin T C} {b d : Bool}
    (eq : MDGrid.owner i=MDGrid.owner j) (same : slot i b=slot j d) : i=j ∧ b=d := by
  rcases i with _ | (⟨t,u⟩|t|⟨c,u⟩) <;> rcases j with _ | (⟨w,v⟩|w|⟨z,v⟩)
  all_goals simp [MDGrid.owner] at eq
  all_goals try cases eq
  all_goals try cases u
  all_goals try cases v
  all_goals cases b <;> cases d <;> simp [slot] at same ⊢


theorem branch_fit {i : Pin T C} {b : Bool} {p : Spot} (h : p∈branch N i b) :
    0≤p.1 ∧ p.1<17*(width N:Int) ∧ 0≤p.2 ∧ p.2≤31 :=
  room_fit N (cable_here N h).1

theorem center_fit {g : Option (Sum T C)} {p : Spot} (m : p∈centerCells N g) :
    0≤p.1 ∧ p.1<17*(width N:Int) ∧ 0≤p.2 ∧ p.2≤31 :=
  room_fit N (body_here N m).1

theorem branch_only {i j : Pin T C} {b d : Bool} {p : Spot}
    (h : p∈branch N i b) (m : p∈branch N j d) : i=j ∧ b=d := by
  obtain ⟨l,_,x⟩ := cable_here N h
  obtain ⟨r,_,y⟩ := cable_here N m
  have e := room_only N l r
  rw [e] at x
  exact owner_slot e (x.symm.trans y)

theorem branch_clear {i : Pin T C} {b : Bool} {g : Option (Sum T C)} {p : Spot}
    (h : p∈branch N i b) (m : p∈centerCells N g) : False := by
  obtain ⟨l,no,_⟩ := cable_here N h
  obtain ⟨r,y⟩ := body_here N m
  rw [room_only N r l] at y
  exact no y

theorem center_only {g h : Option (Sum T C)} {p : Spot}
    (a : p∈centerCells N g) (b : p∈centerCells N h) : g=h :=
  room_only N (body_here N a).1 (body_here N b).1

#print axioms branch_chain
#print axioms branch_fresh
#print axioms branch_fit
#print axioms center_fit
#print axioms branch_only
#print axioms branch_clear
#print axioms center_only

end MDGrid





