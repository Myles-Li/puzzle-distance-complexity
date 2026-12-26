-- SPDX-License-Identifier: MIT
import GridTubeLookup

/-!
从带管号的有限表读取管外分量。用顺序表，不假设常量时间的散列表查号。
单位为固定宽度的记录操作。一次表元的坐标比较和读下项按四单位预留，
四邻接和查重按每个已知格二十四单位预留。对应的实际逻辑输出逐项验证。
-/
namespace Grid.Decoding
open TileCharge Physical Upper.Effort
variable {s t : List Cell} {tab : Book} {L B : Nat}

def seeds (tab : Book) (u : Nat) : List Cell → Meter (List Cell)
  | [] => ⟨[],1⟩
  | x::xs =>
    let old := seeds tab u xs
    let touch := contact tab u x
    let out := if touch.out && !(decide (x∈old.out)) then x::old.out else old.out
    ⟨out, old.cost+touch.cost+4*old.out.length+6⟩

def seedRate (L B : Nat) := 28*B + 4*L + 28

theorem seeds_ok (u : Nat) (cap : s.length≤L) (book : tab.length≤B) :
    (seeds tab u s).out=Scan.origin (read tab) u s ∧
    (seeds tab u s).out.length≤s.length ∧
    (seeds tab u s).cost≤s.length*seedRate L B+1 := by
  induction s with
  | nil => simp [seeds,Scan.origin]
  | cons x xs ih =>
    rw [List.length_cons] at cap
    obtain ⟨eq,len,cost⟩ := ih (by omega)
    obtain ⟨hit,rate⟩ := contact_ok tab u x
    refine ⟨?_,?_,?_⟩
    · simp only [seeds,Scan.origin,eq,hit]
    · simp only [seeds,List.length_cons]
      split <;> first | (rw [List.length_cons]; omega) | omega
    simp only [seeds,List.length_cons,Nat.succ_mul]
    unfold seedRate at *
    omega

def scanNext (t : List Cell) : List Cell → Meter (Option Cell)
  | [] => ⟨none,1⟩
  | x::xs =>
    let fee := 24*t.length+8
    if Scan.frontier t x then ⟨some x,fee⟩ else
      let r := scanNext t xs
      ⟨r.out, r.cost+fee⟩

theorem scanNext_ok (s t : List Cell) :
    (scanNext t s).out=(Scan.find t s).1 ∧
    (scanNext t s).cost≤s.length*(24*t.length+8)+1 := by
  induction s with
  | nil => simp [scanNext,Scan.find]
  | cons x xs ih =>
    have u := Nat.zero_le (xs.length*(24*t.length+8))
    rw [List.length_cons,Nat.succ_mul]
    simp only [scanNext,Scan.find]
    split
    · exact ⟨rfl,by simp only; omega⟩
    exact ⟨ih.1,by simp only; omega⟩

def grow (s : List Cell) : Nat → List Cell → Meter (List Cell)
  | 0,t => ⟨t,1⟩
  | k+1,t =>
    let a := scanNext t s
    match a.out with
    | none => ⟨t,a.cost+4⟩
    | some y =>
      let r := grow s k (y::t)
      ⟨r.out,a.cost+r.cost+4⟩

def growRate (L : Nat) := L*(24*(2*L+1)+8)+5

theorem grow_ok (k : Nat) (cap : s.length≤L) (budget : k+t.length≤2*L+1) :
    (grow s k t).out=(Scan.fill s k t).1 ∧
    (grow s k t).out.length≤k+t.length ∧
    (grow s k t).cost≤k*growRate L+1 := by
  induction k generalizing t with
  | zero => simp [grow,Scan.fill]
  | succ k ih =>
    obtain ⟨eq,cost⟩ := scanNext_ok s t
    have price : (scanNext t s).cost+4≤growRate L := by
      have b : s.length*(24*t.length+8)≤L*(24*(2*L+1)+8) :=
        Nat.mul_le_mul cap (by omega)
      unfold growRate
      omega
    simp only [grow,Scan.fill,eq,Nat.succ_mul]
    have u := Nat.zero_le (k*growRate L)
    cases (Scan.find t s).1 with
    | none => exact ⟨rfl,by simp only; omega,by simp only; omega⟩
    | some y =>
      have b := ih (t:=y::t) (by simp only [List.length_cons]; omega)
      simp only [List.length_cons] at b
      exact ⟨b.1,by simp only; omega,by simp only; omega⟩



def linked (tab : Book) (vis : List Cell) (u v : Nat) : Meter Bool :=
  let free := exposed tab vis
  let init := seeds tab u free.out
  let closed := grow free.out (free.out.length+1) init.out
  let ans := someTrue (contact tab v) closed.out
  ⟨ans.out,free.cost + init.cost + closed.cost + ans.cost + 5*vis.length+12⟩

def linkRate (L B : Nat) :=
  L*(7*B+5) + (L*seedRate L B+1) + ((L+1)*growRate L+1) +
  (2*L+1)*(28*B+22) + 5*L+12

theorem linked_ok (u v : Nat) (cap : s.length≤L) (book : tab.length≤B) :
    (linked tab s u v).out=Scan.paired (read tab) s u v ∧
    (linked tab s u v).cost≤linkRate L B := by
  obtain ⟨eq,len,cost⟩ := exposed_ok tab s
  have len' := Nat.le_trans len cap
  obtain ⟨eq₁,len₁,cost₁⟩ := seeds_ok u len' book
  have budget : (exposed tab s).out.length+1+
      (seeds tab u (exposed tab s).out).out.length≤2*L+1 := by omega
  obtain ⟨eq₂,len₂,cost₂⟩ := grow_ok _ len' budget
  let t := (grow (exposed tab s).out ((exposed tab s).out.length+1)
    (seeds tab u (exposed tab s).out).out).out
  have final : t.length≤2*L+1 := Nat.le_trans len₂ budget
  constructor
  · have any := someTrue_eq _ _ (fun x => (contact_ok tab v x).1) t
    change (someTrue (contact tab v) t).out=_
    rw [any]
    dsimp only [t]
    rw [eq₂,eq₁,eq]
    rfl
  have a := Nat.le_trans cost
    (Nat.mul_le_mul cap (show 7*tab.length+5≤7*B+5 by omega))
  have b := Nat.le_trans cost₁
    (Nat.add_le_add_right (Nat.mul_le_mul_right (seedRate L B) len') 1)
  have c := Nat.le_trans cost₂
    (Nat.add_le_add_right (Nat.mul_le_mul_right (growRate L) (Nat.add_le_add_right len' 1)) 1)
  have d := Nat.le_trans (someTrue_bound (f:=contact tab v) (fun x => (contact_ok tab v x).2) t)
    (Nat.mul_le_mul final (show 28*tab.length+22≤28*B+22 by omega))
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a b) c) d) (Nat.mul_le_mul_left 5 cap)) 12

#print axioms linked_ok

end Grid.Decoding
