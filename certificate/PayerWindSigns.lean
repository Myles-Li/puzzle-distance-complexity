-- SPDX-License-Identifier: MIT
-- 按正、反两向分别收费。投影中匿名牌的有向净位移由空格及保留牌的端点决定。
import PayerFinal
open ClearRows Parking OptimalSearch OptimalSearch.Sliding Belt.Reversed
namespace Geo.Wind
set_option maxHeartbeats 1200000

abbrev D (T : Type) := T × Bool
abbrev Label (n : Nat) := Tag (Number n)
abbrev Face (n : Nat) := D (Label n)
abbrev Real (n : Nat) := D (Full (Number n))
abbrev View (n : Nat) (P : List (Number n)) := Box (Parking.Sub P)

def direction (u v : XY) := decide (v.1<u.1 ∨ v.2<u.2)
def sign (a : Bool) : Int := if a then 1 else -1
def diff (d : Bool) (u v : XY) := mainAxis d u-mainAxis d v
def ruleD (n : Nat) (P : List (Number n)) (x : View n P) (a : Face n) (y : View n P) :=
  rule n P x a.1 y ∧ a.2=direction x.2 y.2

variable {n : Nat} {P : List (Number n)} {i : Number n}
  {x y : View n P} {u v : XY} {a : Face n}

def track {n : Nat} {P : List (Number n)} (d : Bool) (x : View n P) (i : Number n) : Int :=
  if h : i∈P then mainAxis d (x.1 ⟨i,h⟩) else 0

def tot {T : Type} (f : T → Int) : List T → Int
  | [] => 0
  | z::zs => f z+tot f zs

def potential {n : Nat} {P : List (Number n)} (x : View n P) (q : Label n) : Int :=
  match q.1 with
  | some i => track q.2 x i
  | none => -mainAxis q.2 x.2-tot (track q.2 x) P

def balance {T : Type} [DecidableEq T] (q : T) (l : List (D T)) : Int :=
  (count (q,true) l:Int)-count (q,false) l

theorem plus {T : Type} [DecidableEq T] (q : T) (l r : List (D T)) :
    balance q (l++r)=balance q l+balance q r := by
  simp only [balance,count_add]
  omega

theorem single {T : Type} [DecidableEq T] (q : T) (a : D T) :
    balance q [a]=if a.1=q then sign a.2 else 0 := by
  obtain ⟨p,b⟩ := a
  by_cases eq : p=q
  · subst p;cases b <;> simp [balance,sign,count]
  cases b <;> simp [balance,count,eq,Ne.symm eq]

theorem adjacent (e : Adj u v) (d : Bool) :
    diff d u v=(if vertical u v=d then sign (direction u v) else 0) := by
  unfold Adj at e
  cases d <;> simp [diff,mainAxis,vertical,sign,direction]
  all_goals repeat' first | omega | split

theorem tracked (e : ruleD n P x a y) (i : Number n) (d : Bool) :
    track d y i-track d x i = if a.1.1=some i then diff d x.2 y.2 else 0 := by
  by_cases keep : i∈P
  · let j : Parking.Sub P := ⟨i,keep⟩
    simp only [track,dif_pos keep]
    change mainAxis d (y.1 j)-mainAxis d (x.1 j) = _
    have hit : x.1 j=y.2 ↔ a.1.1=some i := e.1.2.2.2.2.2.2 j
    rw [e.1.2.2.2.1]
    by_cases eq : x.1 j=y.2
    · simp [scatter,eq,hit.mp eq,diff]
    simp [scatter,eq,mt hit.mpr eq]
  have ne : a.1.1≠some i := by
    rcases e.1.2.2.2.2.2.1 with off|⟨j,status⟩
    · simp [off]
    intro hit
    exact keep (Option.some.inj (status.symm.trans hit) ▸ j.property)
  simp [track,keep,ne]

theorem summing {T : Type} [DecidableEq T] (v : Option T) (f g : T → Int) (r : Int)
    (s : List T) (clean : Distinct s) (eq : ∀ i,g i-f i=if v=some i then r else 0) :
    tot g s-tot f s=
      match v with
      | some i => if i∈s then r else 0
      | none => 0 := by
  induction s with
  | nil => cases v <;> simp [tot]
  | cons j s ih =>
    obtain ⟨fresh,clean⟩ := clean
    have rest := ih clean
    have cur := eq j
    cases v with
    | none =>
      simp [tot] at rest cur ⊢
      omega
    | some i =>
      by_cases same : i=j
      · subst i
        simp [tot,fresh] at rest cur ⊢
        omega
      simp [tot,same] at rest cur ⊢
      omega

theorem anonymous (e : ruleD n P x a y) (clean : Distinct P) (d : Bool) :
    potential y (none,d)-potential x (none,d)=
      if a.1.1=none then diff d x.2 y.2 else 0 := by
  have total := summing a.1.1 (track d x) (track d y) (diff d x.2 y.2) P clean
    (fun i => tracked e i d)
  obtain ⟨⟨tag,kind⟩,b⟩ := a
  cases tag with
  | none =>
    simp [potential,diff] at total ⊢
    omega
  | some i =>
    have inside : i∈P := by
      rcases e.1.2.2.2.2.2.1 with no|⟨j,somej⟩
      · contradiction
      have eq : i = j.val := Option.some.inj somej
      exact eq.symm ▸ j.property
    simp [potential,inside,diff] at total ⊢
    omega

theorem displacement (e : ruleD n P x a y) (clean : Distinct P) (q : Label n) :
    potential y q-potential x q=balance q [a] := by
  obtain ⟨tag,d⟩ := q
  have h : potential y (tag,d)-potential x (tag,d)=
      if a.1.1=tag then diff d x.2 y.2 else 0 := by
    cases tag with
    | none => exact anonymous e clean d
    | some i => exact tracked e i d
  rw [h,single,adjacent e.1.2.2.1,e.2,←e.1.2.2.2.2.1]
  obtain ⟨⟨j,c⟩,b⟩ := a
  by_cases same : j=tag <;> simp [same]

#print axioms tracked
#print axioms anonymous
#print axioms displacement
end Geo.Wind
