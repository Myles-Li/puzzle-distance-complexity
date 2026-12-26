-- 把固定尺寸的所有置换作为有限样本。建立无重复枚举，不把其存在性当作假设。
import sparse.ExactOrbit
import sparse.SampleTail
namespace SampleFlux
open Freight SharedLine SlideCore SharedGrid
variable {α : Type} {P : α → Prop} {A : Nat → α} {n K M : Nat}

structure Roster (P : α → Prop) (M : Nat) (A : Nat → α) : Prop where
  ok : ∀ i, i<M → P (A i)
  sep : Sep M A
  covers : ∀ x, P x → Covers M A x

theorem roster (default : α) (code : α → Nat)
    (bound : ∀ x, P x → code x<K)
    (uniq : ∀ x y, P x → P y → code x=code y → x=y) :
    ∃ M A, Roster P M A := by
  let Q := fun m => ∃ a : Nat → α, (∀ i, i<m → P (a i)) ∧ Sep m a
  have zero : Q 0 := ⟨fun _ => default,fun _ h => by omega,fun _ _ h => by omega⟩
  obtain ⟨m,⟨a,ok,sep⟩,low⟩ := minimum (fun i => K-i) (show ∃ i, Q i from ⟨0,zero⟩)
  refine ⟨m,a,ok,sep,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro no
  have more : Q (m+1) := ⟨_,push_all ok hx,push_sep sep no⟩
  have l := low _ more
  obtain ⟨b,bb,ss⟩ := more
  have d : Sep (m+1) (fun i => code (b i)) :=
    fun i j hi hj h => ss _ _ hi hj (uniq _ _ (bb _ hi) (bb _ hj) h)
  have cap := inc_card d (M:=K) (g:=id) (fun i hi => ⟨_,bound _ (bb i hi),rfl⟩)
  omega

theorem Roster.closed (u : Roster P M A) (r : α → α)
    (ok : ∀ x, P x → P (r x)) (both : ∀ x, P x → r (r x) = x)
    (w : α → Nat) :
    total M (fun i => w (A i)) = total M (fun i => w (r (A i))) := by
  let _ := Classical.typeDecidableEq α
  have d : Sep M (fun i => r (A i)) := by
    intro i j hi hj e
    have v := congrArg r e
    rw [both _ (u.ok i hi),both _ (u.ok j hj)] at v
    exact u.sep _ _ hi hj v
  apply Nat.le_antisymm
  · apply inc_total u.sep
    intro i hi
    obtain ⟨j,hj,e⟩ := u.covers _ (ok _ (u.ok i hi))
    exact ⟨j,hj,by dsimp only;rw [e,both _ (u.ok i hi)]⟩
  exact inc_total d (fun i hi => u.covers _ (ok _ (u.ok i hi))) w

def code (n : Nat) (A : Board) : Nat → Nat
  | 0 => 0
  | t+1 => block (n*n) (code n A t) (block n (A (Freight.square n t)).1 (A (Freight.square n t)).2)

variable {B C : Board} {t : Nat}
theorem code_bound (h : ExactShift.Regular n B) (ht : t≤n*n) :
    code n B t < (n*n)^t := by
  induction t with
  | zero => simp [code]
  | succ t ih =>
    have e := h.board.valid _ (square_inside (show t<n*n by omega))
    rw [code,Nat.pow_succ]
    exact bgrow (ih (by omega)) (bgrow e.1 e.2)

theorem code_unique (h : ExactShift.Regular n B) (k : ExactShift.Regular n C)
    (ht : t≤n*n) (eq : code n B t=code n C t) :
    ∀ i, i<t → B (Freight.square n i)=C (Freight.square n i) := by
  induction t with
  | zero => intro i hi;omega
  | succ t ih =>
    intro i hi
    have e := h.board.valid _ (square_inside (show t<n*n by omega))
    have f := k.board.valid _ (square_inside (show t<n*n by omega))
    rw [code,code] at eq
    by_cases top : i=t
    · subst i
      have u := congrArg (fun x => x%(n*n)) eq
      simp only [bmod (bgrow e.1 e.2),bmod (bgrow f.1 f.2)] at u
      apply Prod.ext
      · simpa only [bdiv e.2,bdiv f.2] using congrArg (fun x => x/n) u
      simpa only [bmod e.2,bmod f.2] using congrArg (fun x => x%n) u
    apply ih (by omega) _ i (by omega)
    simpa only [bdiv (bgrow e.1 e.2),bdiv (bgrow f.1 f.2)] using congrArg (fun x => x/(n*n)) eq

theorem all_permutations (n : Nat) :
    ∃ M A, Roster (ExactShift.Regular n) M A := by
  apply roster id (fun A => code n A (n*n)) (fun _ h => code_bound h (Nat.le_refl _))
  intro A B a b eq
  funext x
  by_cases h : inside n x
  · obtain ⟨i,hi,e⟩ := square_hit h
    rw [←e]
    exact code_unique a b (Nat.le_refl _) eq _ hi
  have a0 : A x=x := Classical.byContradiction (fun q => h (a.ok x q))
  have b0 : B x=x := Classical.byContradiction (fun q => h (b.ok x q))
  exact a0.trans b0.symm

#print axioms all_permutations
end SampleFlux

namespace SampleFlux
open Freight SharedLine SlideCore
variable {M n : Nat} {A : Nat → Board}

def image (n : Nat) (g : Cell → Bool) (B : Board) (i : Nat) :=
  if i<n*n then g (B (Freight.square n i)) else false

theorem observed (r : Roster (ExactShift.Regular n) M A) (g : Cell → Bool) :
    Uniform M (n*n) (Whole n (fun x => bit (g x))) (fun a => image n g (A a)) := by
  constructor
  · intro a ha
    have h := (r.ok a ha).board
    let L := fun i => A a (Freight.square n i)
    have sep : Sep (n*n) L := by
      intro i j hi hj eq
      exact square_sep _ _ _ hi hj (h.inj _ _ (square_inside hi) (square_inside hj) eq)
    have on (i) (hi : i<n*n) : inside n (L i) := h.valid _ (square_inside hi)
    refine Eq.trans (total_change _ (g:=fun i => bit (g (L i))) ?_) ?_
    · intro i hi;simp [image,hi,L]
    apply Nat.le_antisymm (below_whole sep on (fun x => bit (g x)))
    exact inc_total (square_sep n)
      (fun _ hi => full sep on (Nat.le_refl _) (square_inside hi)) (fun x => bit (g x))
  intro i j hi hj w
  refine Eq.trans (r.closed (swap (Freight.square n i) (Freight.square n j))
      (fun _ h => h.sw (square_inside hi) (square_inside hj))
      (fun _ _ => swap_twice _ _ _) (fun B => w (image n g B))) ?_
  apply total_change
  intro a _
  apply congrArg w
  funext k
  by_cases e : k=i
  · subst k;simp [image,trade,hi,hj,swap]
  by_cases f : k=j
  · subst k
    have ne : Freight.square n j ≠ Freight.square n i := fun z => e (square_sep _ _ _ hj hi z)
    simp [image,trade,hi,hj,e,swap,exchange,ne]
  by_cases v : k<n*n
  · have ni : Freight.square n k ≠ Freight.square n i := fun z => e (square_sep _ _ _ v hi z)
    have nj : Freight.square n k ≠ Freight.square n j := fun z => f (square_sep _ _ _ v hj z)
    simp [image,trade,v,e,f,swap,exchange,ni,nj]
  simp [image,trade,v,e,f]

#print axioms observed
end SampleFlux
