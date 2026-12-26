-- SPDX-License-Identifier: MIT
-- 以 n² 进位给每个可解盘编码。最短解每个后缀的剩余距离不同，不能重复盘。
-- 这部分也覆盖局部运输原语尚不能直接应用的 2、3、4 阶。
import SlideLower
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
namespace SlideCore.Finishing
variable {n k l : Nat} {A B : Board} {a b x y : Cell}
def serial (n : Nat) (x : Cell) := x.1*n+x.2

theorem serial_lt (h : inside n x) : serial n x<n*n :=
  Nat.lt_of_lt_of_le (index_lt n h.2) (Nat.mul_le_mul_right _ h.1)

theorem serial_inj (hx : inside n x) (hy : inside n y) (e : serial n x=serial n y) : x=y := by
  obtain ⟨u,v⟩ := index_same hx.2 hy.2 e
  exact Prod.ext u v

def codeList (n : Nat) (A : Board) : List Cell → Nat
  | [] => 0
  | z::L => serial n (A z)+n*n*codeList n A L

theorem code_fits (i : Inj A) (c : Closed n A) (L : List Cell)
    (g : ∀ z∈L, inside n z) : codeList n A L<(n*n)^L.length := by
  induction L with
  | nil => simp [codeList]
  | cons z L ih =>
    obtain ⟨hz,hs⟩ := List.forall_mem_cons.mp g
    have d := serial_lt (i.image c z hz)
    have t : n*n*(codeList n A L+1) ≤ n*n*((n*n)^L.length) :=
      Nat.mul_le_mul_left _ (ih hs)
    rw [Nat.mul_succ] at t
    rw [codeList,List.length_cons,Nat.pow_succ,Nat.mul_comm ((n*n)^L.length)]; omega

theorem code_equal (hn : 0<n) (i : Inj A) (c : Closed n A) (j : Inj B) (d : Closed n B)
    (L : List Cell) (g : ∀ z∈L, inside n z)
    (e : codeList n A L=codeList n B L) : ∀ z∈L, A z=B z := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx,hs⟩ := List.forall_mem_cons.mp g
    have ax := i.image c x hx
    have bx := j.image d x hx
    rw [codeList,codeList] at e
    have z := congrArg (fun t => t%(n*n)) e
    dsimp only at z
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (serial_lt ax),Nat.mod_eq_of_lt (serial_lt bx)] at z
    have t : codeList n A L=codeList n B L := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hn)
      omega
    exact List.forall_mem_cons.mpr ⟨serial_inj ax bx z, ih hs t⟩

def code (n : Nat) (A : Board) := codeList n A (area n n)
theorem area_inside (n : Nat) : ∀ z∈area n n, inside n z := fun _ e => (amem _ _ _).mp e

theorem same_start (hn : 0<n) (r : Run n A id a (corner n) k)
    (s : Run n B id b (corner n) l) (h : code n A=code n B) : A=B ∧ a=b := by
  obtain ⟨ia,ca,ea⟩ := reached r
  obtain ⟨ib,cb,eb⟩ := reached s
  have d := code_equal hn ia ca ib cb _ (area_inside n) h
  have e : A=B := by
    funext x
    by_cases hx : inside n x
    · exact d x ((amem _ _ _).mpr hx)
    have f : A x=x := Classical.byContradiction (fun e => hx (ca _ e))
    have g : B x=x := Classical.byContradiction (fun e => hx (cb _ e))
    exact f.trans g.symm
  subst B
  exact ⟨rfl,ia (ea.trans eb.symm)⟩

def Best (n : Nat) (A : Board) (a : Cell) (k : Nat) :=
  Run n A id a (corner n) k ∧ ∀ l, Run n A id a (corner n) l → k≤l

theorem exists_best (r : Run n A id a (corner n) k) : ∃ t, Best n A a t := by
  induction k with
  | zero => exact ⟨0,r,fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    by_cases h : Run n A id a (corner n) k
    · exact ih h
    exact ⟨k+1,r,fun _ e => Nat.lt_of_not_ge (fun g => h (e.weaken g))⟩

def seqN : Nat → List Nat
  | 0 => []
  | d+1 => d::seqN d
theorem seqLen (d : Nat) : (seqN d).length=d := by induction d <;> simp_all [seqN]
theorem inSeq (z d : Nat) (h : z<d) : z∈seqN d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : z=d
    · subst z; simp [seqN]
    exact List.mem_cons.mpr (Or.inr (ih (by omega)))

def omit (x : Nat) (L : List Nat) := L.filter (fun y => decide (y≠x))
theorem omit_len (x : Nat) (L : List Nat) :
    (omit x L).length≤L.length ∧ (x∈L → (omit x L).length<L.length) := by
  induction L with
  | nil => simp [omit]
  | cons y L ih =>
    by_cases e : y=x
    · subst y
      rw [show omit x (x::L)=omit x L by simp [omit],List.length_cons]
      exact ⟨by omega,fun _ => by omega⟩
    rw [show omit x (y::L)=y::omit x L by simp [omit,e],List.length_cons,List.length_cons]
    exact ⟨by omega,fun h => Nat.succ_lt_succ (ih.2 ((List.mem_cons.mp h).resolve_left (Ne.symm e)))⟩


theorem next_best (u : Best n A a (k+1)) :
    ∃ B b, Best n B b k := by
  obtain ⟨r,opt⟩ := u
  cases r with
  | stop h => have := opt 0 (.stop h); omega
  | @step _ _ _ y _ _ hx hy e tail =>
    refine ⟨_,_,tail,?_⟩
    intro t w
    have := opt (t+1) (.step hx hy e w); omega

-- L 可含重复和无效编号。删去当前起点后仍覆盖更短的所有剩余距离。
theorem no_repeat (hn : 0<n) (u : Best n A a k) (L : List Nat)
    (pool : ∀ B b t, t≤k → Best n B b t → code n B ∈ L) : k<L.length := by
  induction k generalizing L A a with
  | zero =>
    have h := pool _ _ 0 (Nat.le_refl _) u
    cases L with
    | nil => cases h
    | cons => simp
  | succ k ih =>
    have mem := pool _ _ _ (Nat.le_refl _) u
    have d := (omit_len (code n A) L).2 mem
    obtain ⟨B,b,z⟩ := next_best u
    have low : k<(omit (code n A) L).length := by
      apply ih z
      intro C c t ht w
      apply List.mem_filter.mpr
      refine ⟨pool _ _ _ (by omega) w,decide_eq_true ?_⟩
      intro eq
      obtain ⟨rfl,rfl⟩ := same_start hn w.1 u.1 eq
      have := u.2 _ w.1
      omega
    omega

theorem finite_upper (hn : 0<n) : Major n ((n*n)^(n*n)) := by
  rintro A a ⟨k,r⟩
  obtain ⟨t,b⟩ := exists_best r
  have bound := no_repeat hn b (seqN ((n*n)^(n*n))) (by
    intro B s t _ w
    obtain ⟨i,c,_⟩ := reached w.1
    have ok := code_fits i c _ (area_inside n)
    rw [alen] at ok
    exact inSeq _ _ ok)
  rw [seqLen] at bound
  exact b.1.weaken (Nat.le_of_lt bound)
end SlideCore.Finishing
#print axioms SlideCore.Finishing.finite_upper
