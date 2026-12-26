-- SPDX-License-Identifier: MIT
import HammingVerifier

/-! 定长编码对上界计数的作用。每张盘唯一编码，非规范串不计数，补零也须唯一。
    坐标使用长度 n 的一元串，避免取整约定，盘总长 2n³。 -/
namespace PuzzleLogic
open SwitchCost Physical
variable {α : Type} {m n s L K : Nat}

structure Codec (α : Type) (s : Nat) where
  write : α → Bits s
  read : Bits s → α
  correct : ∀ a, read (write a)=a

variable (c : Codec α s)

def Codec.test (z : Bits s) : Bool := decide (distance z (c.write (c.read z))=0)

theorem Codec.accept (z : Bits s) : c.test z=true ↔ z=c.write (c.read z) := by
  simp only [Codec.test,decide_eq_true_eq,ham_zero]

theorem Codec.injective (x y : α) (e : c.write x=c.write y) : x=y := by
  have := congrArg c.read e
  simpa [c.correct] using this

def Codec.pad (m : Nat) : Codec α (s+m) where
  write x := cat (c.write x) (zeros m)
  read z := c.read (headPart s m z)
  correct x := by simp [c.correct]

theorem Codec.padding (z : Bits (s+m)) :
    (c.pad m).test z=true ↔ c.test (headPart s m z)=true ∧ tailPart s m z=zeros m := by
  rw [Codec.accept,Codec.accept]
  simp only [Codec.pad]
  constructor
  · intro e
    have a := congrArg (headPart s m) e
    have b := congrArg (tailPart s m) e
    exact ⟨by simpa using a,by simpa using b⟩
  rintro ⟨a,b⟩
  rw [←a,←b,cat_both]

/-- 计数无关哪种去重次序。特别地，被计算的对象并非编码可能拥有的额外见证。 -/
theorem Codec.counts (H : α → Prop) (k : Nat) :
    Number (fun z => c.test z=true ∧ H (c.read z)) k ↔ Number H k := by
  have transport {i : Nat} (u : Number (fun z => c.test z=true ∧ H (c.read z)) i) :
      Number H i := by
    obtain ⟨zs,⟨simple,list⟩,rfl⟩ := u
    have noDup (xs : List (Bits s)) (d : Simple xs) (good : ∀ z, z∈xs → c.test z=true) :
        Simple (xs.map c.read) := by
      induction xs with
      | nil => trivial
      | cons x t ih =>
        rw [Simple] at d
        rw [List.map_cons,Simple]
        refine ⟨?_,ih d.2 (fun z hz => good z (by simp [hz]))⟩
        intro bad
        obtain ⟨y,mem,e⟩ := List.mem_map.mp bad
        have rx := (c.accept x).mp (good x (by simp))
        have ry := (c.accept y).mp (good y (by simp [mem]))
        have eq : x=y := rx.trans ((congrArg c.write e.symm).trans ry.symm)
        exact d.1 (eq.symm ▸ mem)
    refine ⟨zs.map c.read,⟨noDup zs simple (fun z hz => ((list z).mp hz).1),?_⟩,by simp⟩
    intro a
    constructor
    · intro h
      obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
      exact ((list z).mp m).2
    intro h
    refine List.mem_map.mpr ⟨c.write a,(list _).mpr ?_,c.correct _⟩
    simp [Codec.accept,c.correct,h]
  refine ⟨transport,?_⟩
  intro h
  obtain ⟨i,u⟩ := bitsHaveNumber (fun z => c.test z=true ∧ H (c.read z))
  exact (Number.unique (transport u) h) ▸ u

def finCode (fallback : Fin n) : Codec (Fin n) n where
  write i := unary n i.val
  read z := if h : count z < n then ⟨count z,h⟩ else fallback
  correct i := by
    have bound : i.val≤n := Nat.le_of_lt i.isLt
    simp [unary_count bound,i.isLt]

def posCode (fallback : Pos n) : Codec (Pos n) (n+n) where
  write p := cat ((finCode fallback.1).write p.1) ((finCode fallback.2).write p.2)
  read z := ((finCode fallback.1).read (headPart n n z),
             (finCode fallback.2).read (tailPart n n z))
  correct p := by simp [Codec.correct]

def Codec.array (n : Nat) : Codec (Fin n → α) (s*n) where
  write x := flatten s n (fun i => c.write (x i))
  read z := fun i => c.read (unflatten s n z i)
  correct x := by simp [c.correct]

abbrev CodeSize (n : Nat) := (n+n)*n*n

def boardCode (β : Pos n) : Codec (Board n) (CodeSize n) where
  write A := (((posCode β).array n).array n).write (fun i j => A (i,j))
  read z p := (((posCode β).array n).array n).read z p.1 p.2
  correct A := by simp [Codec.correct]

theorem board_width (n : Nat) : CodeSize n=2*n^3 := by
  simp only [CodeSize,←Nat.two_mul,Nat.mul_assoc]
  rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]

def permTest (A : Board n) : Bool :=
  (locations n).all (fun i => (locations n).all
    (fun j => decide (A i=A j → i=j))) &&
  (locations n).all (fun v => (locations n).any (fun i => decide (A i=v)))

theorem permTest_iff (A : Board n) : permTest A=true ↔ Perm A := by
  simp only [permTest,Perm,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,in_locations,true_implies,true_and]

def filledTest (p q A : Board n) : Bool :=
  permTest A && (locations n).all (fun i => decide (A i=p i ∨ A i=q i))

theorem filledTest_iff (p q A : Board n) : filledTest p q A=true ↔ Filled p q A := by
  simp [filledTest,permTest_iff,Filled,List.all_eq_true]

variable {β : Pos n}

-- 直接给出 #·NP 表示，其中存在路径 w 不参与外层计数。
theorem boardCountYes (cap : Cap (ordinary β) L) (p q : Board n) (k : Nat) :
    Number (fun A => Filled p q A ∧ Reach (ordinary β) A ∧ Within (ordinary β) A K) k ↔
    Number (fun z => (boardCode β).test z=true ∧
      filledTest p q ((boardCode β).read z)=true ∧
      ∃ w, (checkBoard β ((boardCode β).read z) w).1=true ∧
        w.length≤L ∧ w.length≤K) k := by
  rw [←(boardCode β).counts]
  simp only [count_yes_formula cap,filledTest_iff,checkBoard_iff]
  rfl

-- 超限计数另需可达性检验，不把“有可达证书”伪称为全称式。
theorem boardCountNo (cap : Cap (ordinary β) L) (p q : Board n) (k : Nat)
    (test : Board n → Bool) (spec : ∀ A, test A=true ↔ Reach (ordinary β) A) :
    Number (fun A => Filled p q A ∧ Reach (ordinary β) A ∧ ¬Within (ordinary β) A K) k ↔
    Number (fun z => (boardCode β).test z=true ∧
      filledTest p q ((boardCode β).read z)=true ∧ test ((boardCode β).read z)=true ∧
      ∀ w, (checkBoard β ((boardCode β).read z) w).1=true →
        w.length≤L → K<w.length) k := by
  rw [←(boardCode β).counts]
  simp only [count_no_formula cap,filledTest_iff,checkBoard_iff,spec]
  rfl

#print axioms Codec.padding
#print axioms Codec.counts
#print axioms boardCode
#print axioms board_width
#print axioms filledTest_iff
#print axioms boardCountYes
#print axioms boardCountNo
end PuzzleLogic
