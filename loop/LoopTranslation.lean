-- 同时平移牌名和实际位置，把任意指定的列送到第零列，不改变绝对目标。
import LoopExclusive
namespace LoopLock.Translation
open Step LoopLock.Sharp

def move (k : Int) (p : Cell) : Cell := (p.1,p.2+k)
def slide (n k : Int) (p : Cell) := canon n (move k p)
def unitStep (n k : Int) : Step → Step
  | H i d => H i d
  | V j d => V ((j+k)%n) d
def shiftBoard (n k : Int) (P : Board) : Board :=
  fun p => slide n k (P (slide n (-k) p))

def Translated (n k : Int) (P Q : Board) : Prop :=
  ∀ p, inside n p → Q (slide n k p)=slide n k (P p)

variable {n k : Int} {P Q : Board} {p : Cell} {w : Word} {s : Step}

theorem slide_canon (n k : Int) (p : Cell) :
    slide n k (canon n p)=slide n k p := by
  apply canon_same.mpr
  exact ⟨Int.emod_emod _ _,add_congr (Int.emod_emod _ _) _⟩

theorem slide_cancel (h : inside n p) (k : Int) : slide n (-k) (slide n k p)=p := by
  rw [show slide n k p=canon n (move k p) from rfl,slide_canon]
  have e : move (-k) (move k p)=p := by simp [move,Int.add_assoc,show k + -k=0 by omega]
  exact (congrArg (canon n) e).trans (canon_eq h)

theorem slide_back (h : inside n p) (k : Int) : slide n k (slide n (-k) p)=p := by
  have t := slide_cancel h (-k)
  rw [Int.neg_neg] at t; exact t

theorem translate (n k : Int) (P : Board) : Translated n k P (shiftBoard n k P) := by
  intro p hp
  rw [shiftBoard,slide_cancel hp]

theorem Translated.back (a : Translated n k P Q) (pos : 0<n) (h : BoardPerm n P) :
    Translated n (-k) Q P := by
  intro p hp
  have v : inside n (slide n (-k) p) := canon_inside pos _
  have t := a _ v
  rw [slide_back hp] at t
  rw [t,slide_cancel (h.valid _ v)]

theorem move_act (n k : Int) (p : Cell) (s : Step) :
    act n (unitStep n k s) (move k p) = move k (act n s p) := by
  cases s with
  | H i d =>
    by_cases e : p.1%n=i%n <;> simp [act,unitStep,move,e,Int.add_right_comm]
  | V j d =>
    have e : (p.2+k)%n=(j+k)%n ↔ p.2%n=j%n := ⟨add_cancel,fun h => add_congr h k⟩
    simp [unitStep,move,act,Int.emod_emod,e]

theorem move_run (n k : Int) (p : Cell) (w : Word) :
    run n (move k p) (w.map (unitStep n k))=move k (run n p w) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih => rw [List.map_cons,run,run,move_act,ih]

theorem slide_run (n k : Int) (p : Cell) (w : Word) :
    canon n (run n (slide n k p) (w.map (unitStep n k))) =
      slide n k (canon n (run n p w)) := by
  rw [show slide n k p=canon n (move k p) from rfl,run_canon,move_run,slide_canon]
  rfl

theorem legal_step (h : Legal n [s]) (pos : 0<n) (k : Int) :
    Legal n [unitStep n k s] := by
  cases s with
  | H => exact h
  | V i d =>
    refine ⟨by simp [validRows,unitStep],?_⟩
    intro j b m
    simp [unitStep] at m
    rw [m.1]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩

theorem legal_word (h : Legal n w) (pos : 0<n) (k : Int) : Legal n (w.map (unitStep n k)) := by
  induction w with
  | nil => exact h
  | cons s w ih =>
    have t := legal_parts (u:=[s]) (v:=w) h
    exact (legal_step t.1 pos k).append (ih t.2)

theorem slide_solve (a : Translated n k P Q) (pos : 0<n) (sol : Solves n P w) :
    Solves n Q (w.map (unitStep n k)) := by
  intro p hp
  have v : inside n (slide n (-k) p) := canon_inside pos _
  have t := a _ v
  rw [slide_back hp] at t
  rw [t,slide_run,sol _ v,slide_back hp]

theorem slide_reach (a : Translated n k P Q) (pos : 0<n) (sol : Reaches n P w) :
    Reaches n Q (w.map (unitStep n k)) := by
  intro p hp
  have v : inside n (slide n (-k) p) := canon_inside pos _
  have t := a _ v
  rw [slide_back hp] at t
  conv => lhs; rw [←slide_back hp k]
  rw [slide_run,sol _ v,t]

theorem perm (a : Translated n k P Q) (pos : 0<n) (h : BoardPerm n P) (r : Reachable n P) :
    BoardPerm n Q := by
  obtain ⟨_,_,_,sol,_⟩ := r
  exact (slide_reach a pos (sol.reach h)).perm pos

theorem optimal_slide (a : Translated n k P Q) (pos : 0<n) (h : BoardPerm n P)
    (opt : Optimal n P w) : Optimal n Q (w.map (unitStep n k)) := by
  refine ⟨legal_word opt.1 pos k,slide_solve a pos opt.2.1,?_⟩
  intro v l s
  have z := opt.2.2 _ (legal_word l pos (-k)) (slide_solve (a.back pos h) pos s)
  simpa using z

theorem starts_slide (a : Translated n k P Q) (pos : 0<n) (h : BoardPerm n P)
    (e : starts n P s) : starts n Q (unitStep n k s) := by
  obtain ⟨v,opt⟩ := e
  exact ⟨_,optimal_slide a pos h opt⟩

#print axioms starts_slide
end LoopLock.Translation

namespace LoopLock.Translation
open Step LoopLock.Sharp
variable {n c : Int} {P : Board}

theorem shift_reachable (pos : 0<n) (r : Reachable n P) (k : Int) :
    Reachable n (shiftBoard n k P) := by
  obtain ⟨_,w,l,s,_⟩ := r
  exact ⟨_,_,legal_word l pos k,slide_solve (translate n k P) pos s,rfl⟩

theorem column_zero (pos : 0<n) (h : BoardPerm n P) (r : Reachable n P)
    (valid : 0≤c ∧ c<n) :
    starts n (shiftBoard n (-c) P) (V 0 true) ↔ starts n P (V c true) := by
  have t := translate n (-c) P
  constructor
  · intro e
    have z := starts_slide (t.back pos h) pos (perm t pos h r) e
    simpa [unitStep,Int.emod_eq_of_lt valid.1 valid.2] using z
  · intro e
    have z := starts_slide t pos h e
    simpa [unitStep,show c + -c=0 by omega] using z

#print axioms column_zero
end LoopLock.Translation

namespace LoopLock.Compare
open Step LoopLock.Translation LoopLock.Sharp
open LoopLock.SAT (Raw unpack)

def atZero (xs ys : List Raw) := shiftBoard (n xs ys) (-(col xs ys)) (board xs ys)
def fixedBits (xs ys : List Raw) := encode (n xs ys) 0 [] (atZero xs ys)

variable {xs ys : List Raw}
theorem fixed_iff (p : Proper xs) (q : Proper ys) :
    starts (n xs ys) (atZero xs ys) (V 0 true) ↔ uCount ys ≤ uCount xs :=
  (column_zero (cmp_positive _ _) (cmp_perm p q) (cmp_reachable p q)
    (private_valid (columns_fit (cmp_ok p q) (cmp_side _ _)) (marker_slot p q))).trans
    (cmp_first p q)

theorem fixed_pack (p : Proper xs) (q : Proper ys) :
    let z := unpack (fixedBits xs ys)
    z.word=[] ∧ Reachable z.n z.position ∧
      (starts z.n z.position (V 0 true) ↔ uCount ys ≤ uCount xs) := by
  have shift := translate (n xs ys) (-(col xs ys)) (board xs ys)
  have h := cmp_positive xs ys
  have a : BoardPerm (n xs ys) (atZero xs ys) := perm shift h (cmp_perm p q) (cmp_reachable p q)
  have r : Reachable (n xs ys) (atZero xs ys) :=
    shift_reachable h (cmp_reachable p q) _
  have t := unpack_reachable (k:=0) (w:=[]) (Int.le_of_lt h)
    (Nat.zero_le _) (Nat.zero_le _) (nilLegal _) a r
  have e := unpack_encode (k:=0) (w:=[]) (P:=atZero xs ys) (Int.le_of_lt h)
    (Nat.zero_le _) (Nat.zero_le _) (nilLegal _)
  rw [fixedBits,e]
  rw [e] at t
  refine ⟨rfl,t,?_⟩
  dsimp only
  simp only [starts,read_optimal a]
  exact fixed_iff p q

#print axioms fixed_pack
end LoopLock.Compare

namespace LoopLock.Query
open Step LoopLock.Compare LoopLock.Sharp
open LoopLock.SAT (unpack)

def fixedInstance {α : Type} (t : Tree α) (f : α → Bool) :=
  fixedBits (testA t f) (testB t f)

variable {α : Type} {t : Tree α} {b d : Nat}
theorem oracle_fixed (h : Bounded b d t) (f : α → Bool) :
    let z := unpack (fixedInstance t f)
    z.word=[] ∧ Reachable z.n z.position ∧ (starts z.n z.position (V 0 true) ↔ f (answer t)=true) := by
  have c := fixed_pack (proper h (fun v => !(f v))) (proper h f)
  exact ⟨c.1,c.2.1,c.2.2.trans (compare_answer t f)⟩

theorem fixed_size (h : Bounded b d t) (f : α → Bool) :
    (fixedInstance t f).length≤bitSize (maxN (2*batchBound b d)) := by
  have x := batch_le h (fun v => !(f v))
  have y := batch_le h f
  have e := cmp_size (proper h (fun v => !(f v))) (proper h f)
  unfold fixedInstance fixedBits
  apply encode_size _ (w:=[]) (Nat.zero_le _)
  exact Nat.le_trans e (maxN_mono (by omega))

#print axioms oracle_fixed
#print axioms fixed_size
end LoopLock.Query
