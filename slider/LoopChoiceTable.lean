-- SPDX-License-Identifier: MIT
import LoopChoiceData

/-!
任意标签置换转按格查表。只顺序枚举 n² 个实格，不调用选择公理来算标签。
固定表以后，标签位置以及可达字的判断都与盘外函数值无关。
-/
namespace LoopLock.Choice
variable {n : Int} {P Q U V A B : Board} {p : Cell}

def stripe (r : Int) : Nat → List Cell
  | 0 => []
  | m+1 => (r,(m:Int))::stripe r m

def cells (width : Nat) : Nat → List Cell
  | 0 => []
  | m+1 => stripe m width ++ cells width m

theorem mem_stripe (p : Cell) (r : Int) (m : Nat) :
    p∈stripe r m ↔ p.1=r ∧ 0≤p.2 ∧ p.2<(m:Int) := by
  rcases p with ⟨a,b⟩
  induction m with
  | zero => simp [stripe]; omega
  | succ m ih =>
    simp only [stripe,List.mem_cons,Prod.mk.injEq,ih]
    omega

theorem mem_cat (p : Cell) (as bs : List Cell) : p∈as++bs ↔ p∈as ∨ p∈bs := by
  induction as <;> simp_all [or_assoc]

theorem mem_cells (p : Cell) (w m : Nat) :
    p∈cells w m ↔ (0≤p.1 ∧ p.1<(m:Int)) ∧ 0≤p.2 ∧ p.2<(w:Int) := by
  induction m with
  | zero => simp [cells]; omega
  | succ m ih =>
    rw [cells,mem_cat,mem_stripe,ih]
    omega

theorem mem_board (p : Cell) (n : Int) : p∈cells n.toNat n.toNat ↔ inside n p := by
  rw [mem_cells,inside]
  cases n with
  | ofNat m => rfl
  | negSucc m =>
    change (0≤p.1 ∧ p.1<0) ∧ 0≤p.2 ∧ p.2<0 ↔ _
    have neg : Int.negSucc m < 0 := Int.negSucc_lt_zero m
    omega

theorem length_stripe (r : Int) (m : Nat) : (stripe r m).length=m := by
  induction m <;> simp_all [stripe]

theorem length_cells (w m : Nat) : (cells w m).length=w*m := by
  induction m with
  | zero => simp [cells]
  | succ m ih => simp [cells,length_stripe,ih,Nat.mul_succ,Nat.add_comm]

def findLabel (P : Board) (q : Cell) : List Cell → Cell
  | [] => q
  | p::ps => if P p=q then p else findLabel P q ps

def tableOf (n : Int) (P : Board) : Board :=
  fun q => findLabel P q (cells n.toNat n.toNat)

theorem findLabel_ok (perm : BoardPerm n P) (hp : inside n p)
    (ps : List Cell) (valid : ∀ q, q∈ps → inside n q) (mem : p∈ps) :
    findLabel P (P p) ps=p := by
  induction ps with
  | nil => simp at mem
  | cons q ps ih =>
    rw [findLabel]
    split
    · rename_i e
      exact perm.inj q p (valid q (List.mem_cons_self _ _)) hp e
    rename_i e
    refine ih (fun z hz => valid z (List.mem_cons.mpr (.inr hz))) ?_
    exact (List.mem_cons.mp mem).resolve_left (fun a => e (congrArg P a.symm))

theorem Table.ofLeft (perm : BoardPerm n P) (h : ∀ p, inside n p → U (P p)=p) :
    Table n P U := by
  refine ⟨⟨?_,?_,?_⟩,h⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := perm.surj q hq
    rw [h p hp]
    exact hp
  · intro a b ha hb eq
    obtain ⟨p,hp,rfl⟩ := perm.surj a ha
    obtain ⟨q,hq,rfl⟩ := perm.surj b hb
    rw [h p hp,h q hq] at eq
    exact congrArg P eq
  intro p hp
  exact ⟨P p,perm.valid p hp,h p hp⟩

theorem tableOf_ok (perm : BoardPerm n P) : Table n P (tableOf n P) :=
  Table.ofLeft perm fun p hp => findLabel_ok perm hp _
    (fun z hz => (mem_board z n).mp hz) ((mem_board p n).mpr hp)

#print axioms length_cells
#print axioms tableOf_ok

theorem Table.reverse (u : Table n P U) (p : BoardPerm n P) : Table n U P := by
  refine ⟨p,?_⟩
  intro q hq
  obtain ⟨a,ha,rfl⟩ := p.surj q hq
  rw [u.2 _ ha]

theorem Table.unique (u : Table n P U) (p : BoardPerm n P) (v : Table n P V) :
    Agrees n U V := by
  intro q hq
  obtain ⟨a,ha,rfl⟩ := p.surj q hq
  exact (u.2 _ ha).trans (v.2 _ ha).symm

theorem Table.positions (u : Table n P U) (p : BoardPerm n P) (q : BoardPerm n Q)
    (v : Table n Q U) : Agrees n P Q :=
  (u.reverse p).unique u.1 (v.reverse q)

theorem Table.eq_iff (u : Table n P U) (p : BoardPerm n P) {s t : Cell}
    (hs : inside n s) (ht : inside n t) : P s=t ↔ U t=s := by
  constructor
  · intro e
    rw [←e,u.2 _ hs]
  intro e
  rw [←e,(u.reverse p).2 _ ht]

theorem Table.canonical (u : Table n P U) (p : BoardPerm n P) :
    Agrees n U (tableOf n P) := u.unique p (tableOf_ok p)

/-- 同一格表给出的两种标签位置函数，在任意给定走法上有完全相同的判定。 -/
theorem Table.words (u : Table n P U) (p : BoardPerm n P) (q : BoardPerm n Q)
    (v : Table n Q U) (s : Word) :
    (Reaches n P s ↔ Reaches n Q s) ∧ (Solves n P s ↔ Solves n Q s) := by
  have eq := u.positions p q v
  constructor
  · exact ⟨fun a i hi => (a i hi).trans (eq i hi),fun a i hi => (a i hi).trans (eq i hi).symm⟩
  constructor
  · intro a i hi
    rw [←eq i hi]
    exact a i hi
  intro a i hi
  rw [eq i hi]
  exact a i hi

theorem Both.reverse (m : Both n U V A) (u : Table n U P) (v : Table n V Q)
    (t : Table n A B) : Both n P Q B := by
  refine ⟨t.1,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := m.1.surj q hq
  rw [t.2 _ hp]
  rcases m.2 p hp with e|e
  · left
    rw [e,u.2 _ hp]
  right
  rw [e,v.2 _ hp]

#print axioms Table.unique
#print axioms Table.positions
#print axioms Table.words
#print axioms Both.reverse

end LoopLock.Choice
