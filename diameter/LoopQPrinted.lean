-- SPDX-License-Identifier: MIT
-- 以逐格打印的有限标签表为判断对象。检验程序比较两份实际长度为 n² 的表，不读盘外值。
import LoopQSpectrum
namespace LoopLock.Audit
open Step Choice Tables Quant Family.Net Odd
set_option maxHeartbeats 900000

variable {n k d : Int} {A : Board} {w : Word} {cs : SAT.Raw} {q : Nat}
  {x : Fin q → Bool} {l : List Cell}

def arrival (n : Int) (w : Word) : List Cell :=
  (cells n.toNat n.toNat).map (fun p => canon n (run n p w))

def AtLength (n : Int) (l : List Cell) (d : Int) :=
  ∃ w, Legal n w ∧ arrival n w=l ∧ (w.length:Int)=d

theorem arrival_ok (n : Int) (A : Board) (w : Word) :
    arrival n w=printTable n A ↔ Reaches n A w :=
  print_eq (P:=fun p => canon n (run n p w)) (Q:=A)

theorem print_check (n : Int) (A : Board) (d : Int) :
    AtLength n (printTable n A) d ↔ ∃ w, Wins n d A w := by
  unfold AtLength Wins
  simp only [arrival_ok]

theorem short_list (h : SAT.Three cs) (u : printed cs q l) :
    ∃ x : Fin q → Bool, drawn cs q x=l ∧ (∀ y, drawn cs q y=l → x=y) ∧
     AtLength (sideN cs q) l (budgetK cs q+2) ∧
     (∀ w, Legal (sideN cs q) w → arrival (sideN cs q) w=l →
       (w.length:Int)<budgetK cs q+2 →
       (w.length:Int)=budgetK cs q ∧ Hamiltonian (net cs q).vs ((net cs q).edges x) ∧
       Accept cs x) ∧
     ∀ d : Int, d+1<sideN cs q →
       (AtLength (sideN cs q) l d ↔ d%2=(budgetK cs q)%2 ∧
        (budgetK cs q+2≤d ∨ (d=budgetK cs q ∧ Accept cs x))) := by
  obtain ⟨A,m,rfl⟩ := u
  obtain ⟨x,s⟩ := (available _ h).mp m
  have e := (visible h s).symm
  refine ⟨x,e,fun _ t => pure h (e.trans t.symm),?_,?_,?_⟩
  · exact (print_check _ _ _).mpr ⟨_,guaranteed h s⟩
  · intro w a r f
    exact short_decode h s a ((arrival_ok _ _ _).mp r) f
  exact fun d z => (print_check _ _ _).trans (spectrum h s z)

theorem length_test (h : SAT.Three cs) (x : Fin q → Bool) :
    AtLength (sideN cs q) (drawn cs q x) (budgetK cs q) ↔ Accept cs x := by
  have s := completed h x
  rw [drawn,print_check]
  constructor
  · rintro ⟨w,a,r,e⟩
    exact (short_decode h s a r (by omega)).2.2
  rintro ⟨v,a,t⟩
  exact ⟨_,witness_route h s v a t⟩

theorem universal_length (h : SAT.Three cs) (q : Nat) :
    (∀ l, printed cs q l → AtLength (sideN cs q) l (budgetK cs q)) ↔
      ∀ x : Fin q → Bool, Accept cs x := by
  constructor
  · intro f x
    exact (length_test h x).mp (f _ ⟨_,found h (completed h x),rfl⟩)
  rintro f l ⟨A,m,rfl⟩
  obtain ⟨x,s⟩ := (available _ h).mp m
  rw [visible h s]
  exact (length_test h _).mpr (f x)

theorem worst_plus_one (h : SAT.Three cs) (q : Nat) :
    Worst (sideN cs q) (table cs q (off _)) (table cs q (on _)) (budgetK cs q+1)
      ↔ ∀ x : Fin q → Bool, Accept cs x := by
  constructor
  · intro f x
    have s := completed h x
    obtain ⟨w,a,r,c⟩ := f _ (found h s)
    exact (short_decode h s a r (by omega)).2.2
  intro f A m
  obtain ⟨w,l,r,c⟩ := (universal q h).mpr f A m
  exact ⟨w,l,r,Int.le_trans c (by unfold budgetK; omega)⟩

theorem worst_all (h : SAT.Three cs) (q : Nat) (d : Int) :
    Worst (sideN cs q) (table cs q (off _)) (table cs q (on _)) d ↔
      budgetK cs q+2≤d ∨
       (budgetK cs q≤d ∧ ∀ x : Fin q → Bool, Accept cs x) := by
  constructor
  · intro f
    by_cases z : budgetK cs q+2≤d
    · exact .inl z
    have dec (x : Fin q → Bool) : budgetK cs q≤d ∧ Accept cs x := by
      have s := completed h x
      obtain ⟨w,a,r,c⟩ := f _ (found h s)
      have t := short_decode h s a r (by omega)
      exact ⟨by have := t.1; omega,t.2.2⟩
    exact .inr ⟨(dec (off _)).1,fun x => (dec x).2⟩
  rintro (g|⟨g,f⟩) A m
  · obtain ⟨w,l,r,c⟩ := enough h m
    exact ⟨w,l,r,Int.le_trans c g⟩
  obtain ⟨w,l,r,c⟩ := (universal q h).mpr f A m
  exact ⟨w,l,r,Int.le_trans c g⟩

end LoopLock.Audit
#print axioms LoopLock.Audit.arrival
#print axioms LoopLock.Audit.short_list
#print axioms LoopLock.Audit.length_test
#print axioms LoopLock.Audit.universal_length
#print axioms LoopLock.Audit.worst_plus_one
#print axioms LoopLock.Audit.worst_all
