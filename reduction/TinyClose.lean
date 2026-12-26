-- SPDX-License-Identifier: MIT
import TinyBranches
/-!
第二张表提供每张盘的四个记录。每条记录索引一张牌，必要时索引一个后继。
按树形分块核验，以便复编译时分开核对各段。
-/
open ClearRows Parking OptimalSearch Belt.Reversed
namespace Geo.Tiny
set_option maxHeartbeats 1200000

def stride : Nat := 2097152

def tally (root extra : Table) (c ways mask : Nat) : Bool :=
  match inspect root extra c .up (mask%stride),
        inspect root extra c .dn (mask/stride%stride),
        inspect root extra c .lt (mask/stride^2%stride),
        inspect root extra c .rt (mask/stride^3) with
  | some u,some v,some l,some r => decide (ways=1+u+v+l+r)
  | _,_,_,_ => false

theorem tally_sound {root extra : Table} {c ways mask : Nat}
    (full : Belt.Solid 5 (board c)) (ok : tally root extra c ways mask=true) :
    Rule (indexed root extra) (board c) ways := by
  unfold tally at ok
  split at ok
  · rename_i u v l r ha hb hc hd
    exact ⟨u,v,l,r,of_decide_eq_true ok,inspect_ok _ _ full ha,inspect_ok _ _ full hb,
      inspect_ok _ _ full hc,inspect_ok _ _ full hd⟩
  contradiction

def checks (root extra : Table) : Table → Table → Bool
  | .row c _,.row k a => tally root extra c k a
  | .fork l r,.fork t u => checks root extra l t && checks root extra r u
  | _,_ => false

def PairOK (root extra t s : Table) :=
  ∀ j, tally root extra (t.lookup j).1 (s.lookup j).1 (s.lookup j).2=true

variable {root extra t s l r : Table}

theorem merge (a : PairOK root extra l t) (b : PairOK root extra r s) :
    PairOK root extra (.fork l r) (.fork t s) := by
  intro j
  simp only [Table.lookup]
  split
  · exact a _
  exact b _

theorem checked (ok : checks root extra t s=true) :
    PairOK root extra t s := by
  induction t generalizing s with
  | row c p =>
    cases s with
    | row => exact fun _ => ok
    | fork => contradiction
  | fork l r hl hr =>
    cases s with
    | row => contradiction
    | fork t u =>
      rw [checks,Bool.and_eq_true] at ok
      exact merge (hl ok.1) (hr ok.2)

theorem full_rule (valid : root.valid root=true) (ok : PairOK root extra root extra) :
    Closed (indexed root extra) := by
  rintro x k ⟨j,rfl,rfl⟩
  have mem := root.lookup_in j
  have full := (Table.reached_aux valid 64 (by omega) mem).1
  exact tally_sound full (ok j)

theorem exact_tree {k n i : Nat} (h : Table.Window root root n)
    (ok : PairOK root extra root extra) (first : (root.lookup i).1=start)
    (ways : (extra.lookup i).1=k) :
    (words 63 S).length=k := by
  have mem : indexed root extra S k :=
    ⟨i,congrArg board first,ways⟩
  exact (full_rule h.1 ok).count _ _ _ mem (Nat.le_of_eq cost)

#print axioms exact_tree
end Geo.Tiny
