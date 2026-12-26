-- SPDX-License-Identifier: MIT
import GridPair

/-!
所有可达补全共享某个未知最短长度。将任意补全和任意合法解一起作为阈值见证，
二分一次取公共长度。如果没有可达补全，两个全称问题都真。否则再问一次
是否有反向最短解。若给了唯一首步承诺，同一个程序也解决共同可选方向。
-/
namespace Grid.Duo

open Physical PuzzleLogic SwitchCost

variable {n L : Nat} {β : Pos n} {p q : Board n}

def pool (β : Pos n) (p q : Board n) : Rules Unit (Board n × List (Pos n)) where
  valid _ z := Filled p q z.1 ∧ (ordinary β).valid z.1 z.2
  size z := z.2.length

theorem pooled (cap : Cap (ordinary β) L) : Cap (pool β p q) L := by
  rintro _ ⟨⟨A,w⟩,fill,ok⟩
  obtain ⟨v,yes,len⟩ := cap A ⟨w,ok⟩
  exact ⟨(A,v),⟨fill,yes⟩,len⟩

def ask (β : Pos n) (p q : Board n) (L k : Nat)
    (z : Bits (ChallengeSize n L)) : Bool :=
  let A := (boardCode β).read (headPart (CodeSize n) (PathSize n L) z)
  let u := tailPart (CodeSize n) (PathSize n L) z
  filledTest p q A && Pass β L A k u

theorem pooled_bits (cap : Cap (ordinary β) L) (k : Nat) :
    Within (pool β p q) () k ↔ ∃ z, ask β p q L k z=true := by
  constructor
  · rintro ⟨⟨A,w⟩,⟨fill,ok⟩,short⟩
    obtain ⟨u,good⟩ := (withinBits cap A k).mp ⟨w,ok,short⟩
    have f := (filledTest_iff p q _).mpr fill
    exact ⟨cat ((boardCode β).write A) u,by simp [ask,Codec.correct,f,good]⟩
  rintro ⟨z,v⟩
  obtain ⟨f,good⟩ := (Bool.and_eq_true _ _).mp v
  obtain ⟨w,ok,short⟩ := (withinBits cap _ k).mpr ⟨_,good⟩
  exact ⟨(_,w),⟨(filledTest_iff p q _).mp f,ok⟩,short⟩

theorem shared {k : Nat} (h : ∃ D, Level β (Filled p q) D)
    (e : Exact (pool β p q) () k) : Level β (Filled p q) k := by
  obtain ⟨⟨A,w⟩,⟨fill,ok⟩,price⟩ := e.value
  obtain ⟨D,level⟩ := h
  have d := level A fill ⟨w,ok⟩
  have val : Exact (ordinary β) A k :=
    ⟨⟨w,ok,Nat.le_of_eq price⟩,fun u v => e.2 (A,u) ⟨fill,v⟩⟩
  exact d.unique val ▸ level

#print axioms pooled
#print axioms ask
#print axioms pooled_bits
#print axioms shared

def required (Q : Bool → Prop) : Option Bool → Prop
  | none => ∃ i, Q i
  | some i => Q i

def agree (β : Pos n) (p q : Board n) (L k : Nat) (i : Option Bool)
    (z : Bits (ChallengeSize n L+ChallengeSize n L)) : Bool :=
  let w := ChallengeSize n L
  match i with
  | none => eitherKnown β L k p q z
  | some j => fixedTest β L k p q j (headPart w w z)

theorem agree_iff {k : Nat} (cap : Cap (ordinary β) L)
    (h : Level β (Filled p q) k) (i : Option Bool) :
    required (CommonMust β (Filled p q)) i ↔ ∀ z, agree β p q L k i z = true := by
  cases i with
  | none => exact any_fixed cap h
  | some i =>
    simp only [required,fixed_bits cap h]
    refine ⟨fun g _ => g _,?_⟩
    intro e z
    simpa only [agree,cat_head] using e (cat z z)

#print axioms agree
#print axioms agree_iff


/-- 查询记录使用左标记表示可达性阈值，右标记表示反例查询。 -/
def procedure (L : Nat) (dist reject : Nat → Bool) : Bool × List (Sum Nat Nat) :=
  let t := valueOrNone dist L
  let a := t.2.map Sum.inl
  match t.1 with
  | none => (true,a)
  | some k => (!reject k,a++[Sum.inr k])

theorem unknown (cap : Cap (ordinary β) L)
    (h : ∃ D, Level β (Filled p q) D) (i : Option Bool) (dist reject : Nat → Bool)
    (a : ∀ k, dist k=true ↔ ∃ z, ask β p q L k z=true)
    (r : ∀ k, reject k=true ↔ ∃ z, agree β p q L k i z=false) :
    ((procedure L dist reject).1=true ↔ required (CommonMust β (Filled p q)) i) ∧
      (procedure L dist reject).2.length ≤ L.log2+3 := by
  have oracle (k : Nat) := (a k).trans (pooled_bits cap k).symm
  obtain ⟨e,b⟩ := totalRead (pooled cap) () dist oracle
  cases key : (valueOrNone dist L).1 with
  | none =>
    rw [key] at e
    have none : ¬PuzzleLogic.Reach (pool β p q) () := e
    have all (j) : CommonMust β (Filled p q) j := by
      rintro A fill ⟨w,ok⟩
      exact False.elim (none ⟨(A,w),fill,ok⟩)
    have yes : required (CommonMust β (Filled p q)) i := by
      cases i
      · exact ⟨false,all false⟩
      exact all _
    simp only [procedure,key,List.length_map]
    exact ⟨⟨fun _ => yes,fun _ => trivial⟩,by omega⟩
  | some k =>
    rw [key] at e
    have level := shared (k:=k) h e
    simp only [procedure,key,List.length_append,List.length_map,List.length_cons,List.length_nil]
    refine ⟨?_,by omega⟩
    rw [agree_iff cap level]
    constructor
    · intro good z
      cases ok : agree β p q L k i z
      · have bad := (r k).mpr ⟨z,ok⟩
        simp [bad] at good
      rfl
    intro all
    have no : reject k=false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨z,bad⟩ := (r k).mp yes
      rw [all z] at bad
      contradiction
    simp [no]

#print axioms procedure
#print axioms unknown


/-- 具体滑块的两张补全表。除首步选项和显式表外，无须提供共同距离。 -/
theorem hidden_upper (h : ∃ D, Level β (Filled p q) D)
    (i : Option Bool) (dist reject : Nat → Bool)
    (a : ∀ k, dist k=true ↔ ∃ z, ask β p q (Sync.limit n) k z=true)
    (r : ∀ k, reject k=true ↔ ∃ z, agree β p q (Sync.limit n) k i z=false) :
    let z := procedure (Sync.limit n) dist reject
    (z.1=true ↔ required (CommonMust β (Filled p q)) i) ∧
      (Unanimous β (Filled p q) → (z.1=true ↔ required (Common β (Filled p q)) i)) ∧
      z.2.length ≤ (Sync.limit n).log2+3 := by
  have cap := (Sync.all_caps β).1
  obtain ⟨test,bound⟩ := unknown cap h i dist reject a r
  refine ⟨test,?_,bound⟩
  intro one
  apply test.trans
  cases i
  · exact (exists_congr (same_test cap one)).symm
  exact (same_test cap one _).symm

#print axioms hidden_upper

end Grid.Duo
