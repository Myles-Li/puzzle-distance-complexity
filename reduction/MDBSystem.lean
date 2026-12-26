-- SPDX-License-Identifier: MIT
import MDBTape
import MDBSource
import MDTableEvents
/-!
已有真实有限网络表时的统一输出。表内后继以顺序扫描实现。
在经过审查的布局预算上，对每个记录操作都预留一次正向、一次逆向查表，
另付读表头、扫描长度、输出边长的费用。保底模式只分类固定的标签。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid Belt.Reversed
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 2000

structure Result where
  n : Nat
  sheet : Sheet n
  steps : List Arrow.Dir

def liftTime (m g : Nat) := (2*m+3)*g+8*(m+1)
def overhead (n : Nat) := 900*((n*n+1)*(n*n+1))

variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
    {ρ : T → Bool} {xs : List (MDFlow.Port T C)}

def build (ρ : T → Bool) (xs : List (MDFlow.Port T C)) : Bill Result :=
  let g := MDGrid.Tables.build N
  let b := book N g.val
  let u := rescue N g.val ρ xs
  ⟨⟨(layout N).n,b.val,u.val⟩,
    liftTime (Source.width N) g.time + b.time + u.time + 1⟩

def expected (ρ : T → Bool) (xs : List (MDFlow.Port T C)) : Result :=
  let n := (layout N).n
  ⟨n,entries n (board n (printing N)),directions N ρ xs⟩

theorem bound (m n s g b u : Nat) (a : m≤s) (t : s≤n*n)
    (G : g≤5*(n*n)) (B : b≤120*((n*n+1)*(n*n+1))) (U : u≤721*((s+1)*(s+1))) :
    liftTime m g + b + u + 1 ≤ overhead n := by
  have i := Nat.le_trans a t
  have A := Nat.mul_le_mul (Nat.add_le_add_right t 1) (Nat.add_le_add_right t 1)
  have E := Nat.le_trans U (Nat.mul_le_mul_left 721 A)
  have K := Nat.mul_le_mul (show 2*m+3≤2*(n*n)+3 by omega) G
  have expand : (2*(n*n)+3)*(5*(n*n))=10*((n*n)*(n*n))+15*(n*n) := by
    rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_left_comm (n*n) 5]
    omega
  rw [expand] at K
  have z := Nat.zero_le ((n*n)*(n*n))
  unfold liftTime overhead
  simp only [Nat.add_mul,Nat.mul_succ,Nat.one_mul] at E B K ⊢
  omega

theorem build_ok (v : MDFlow.Valid N ρ xs) :
    (build N ρ xs).val=expected N ρ xs ∧
    (build N ρ xs).time≤overhead (layout N).n := by
  have g := MDGrid.Tables.audited N
  have b := book_ok N
  have u := rescue_ok N v
  have w : Source.width N≤size N := by
    have s := requests N
    rw [Script.requests] at s
    rw [Source.width]
    omega
  have z : size N≤(layout N).n*(layout N).n := by have a := (area N).1; omega
  simp only [build,g.1,b.1,u.1]
  exact ⟨rfl,bound _ _ _ _ _ _ w z g.2.2 b.2 u.2⟩

theorem monotone {i j : Nat} (h : i≤j) : overhead i ≤ overhead j :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul h h) _)
    (Nat.add_le_add_right (Nat.mul_le_mul h h) _))

def fromData (b : Bill (Source.Data T C)) (safe : Source.Safe b.val)
    (ρ : T → Bool) : Bill Result :=
  let r := build (Source.network b.val safe) ρ b.val.trace
  ⟨r.val,b.time+r.time+1⟩

theorem fromData_ok {b : Bill (Source.Data T C)}
    (ready : Source.Ready N xs b.val) (v : MDFlow.Valid N ρ xs) :
    (fromData b ready.safe ρ).val=expected N ρ xs ∧
    (fromData b ready.safe ρ).time≤b.time+overhead (layout N).n+1 := by
  simp only [fromData,Source.network_eq ready,ready.s]
  have a := build_ok N v
  exact ⟨a.1,by omega⟩

#print axioms build_ok
#print axioms fromData_ok


end MDBudget.Output
