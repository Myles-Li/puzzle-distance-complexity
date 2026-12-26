-- SPDX-License-Identifier: MIT
-- 有时钟的确定性自适应机。历史以最近答案在前存储。
-- 真路径可调用未知 D，候选路径只查看有限表。错误表无任何访问数量承诺。
import AdapTab
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
namespace SizeGate.Adaptive
open Threshold Mode

inductive Next where
  | stop (accept : Bool)
  | ask (word : Tape)
abbrev Machine := Bits → Next
abbrev Generator := Circuit → Machine
variable {D : Nat → Nat} {M : Machine} {T : Table} {j c n L : Nat} {h : Bits}

def answerD (D : Nat → Nat) (w : Tape) : Bool :=
  match parse unary w with
  | none => false
  | some (n,k) => decide (D n≤k)
theorem answer_ok (D : Nat → Nat) (w : Tape) :
    answerD D w=true ↔ Gate (threshold D) unary w := by
  unfold answerD Gate
  cases e : parse unary w with
  | none => simp
  | some y => obtain ⟨n,k⟩ := y; simp [threshold]

def actual (D : Nat → Nat) (M : Machine) : Nat → Bits → Bool × List Tape
  | 0,_ => (false,[])
  | t+1,history =>
    match M history with
    | .stop b => (b,[])
    | .ask w =>
      let r := actual D M t (answerD D w::history)
      (r.1,w::r.2)

def trial (T : Table) (M : Machine) : Nat → Bits → Bool
  | 0,_ => false
  | t+1,history =>
    match M history with
    | .stop b => b
    | .ask w =>
      match parse unary w with
      | none => trial T M t (false::history)
      | some (n,k) =>
        match get T n with
        | none => false
        | some d => trial T M t (decide (d≤k)::history)

def Visits (xs : List Tape) (n : Nat) := ∃ w∈xs, ∃ k, parse unary w=some (n,k)
def Limited (c L : Nat) (xs : List Tape) :=
  (∀ w∈xs, w.length≤L) ∧
  ∃ ns : List Nat, ns.length≤c ∧ ∀ n, n∈ns ↔ Visits xs n

theorem visit_tail {w : Tape} {xs : List Tape} (q : Visits xs n) : Visits (w::xs) n := by
  obtain ⟨z,hz,k,e⟩ := q
  exact ⟨z,List.mem_cons.mpr (Or.inr hz),k,e⟩
theorem visit_bounded {xs : List Tape} (lim : Limited c L xs) (q : Visits xs n) :
    2≤n ∧ n≤L := by
  obtain ⟨w,hw,k,e⟩ := q
  have r := parsed_size e
  exact ⟨r.1,Nat.le_trans (r.2.2.1 rfl) (lim.1 w hw)⟩

-- 若表中全部实际存入的阈值为真，试验分支接受则真实执行也接受。
theorem trial_sound (ok : Honest D T) (yes : trial T M j h=true) :
    (actual D M j h).1=true := by
  induction j generalizing h with
  | zero => contradiction
  | succ j ih =>
    rw [actual]; rw [trial] at yes
    cases e : M h with
    | stop b => simpa only [e] using yes
    | ask w =>
      cases q : parse unary w with
      | none =>
        simp only [e,q,answerD] at yes ⊢
        exact ih yes
      | some z =>
        obtain ⟨n,k⟩ := z
        cases g : get T n with
        | none => simp [e,q,g] at yes
        | some d =>
          have eq := honest_get ok g
          simp only [e,q,g,answerD,eq] at yes ⊢
          exact ih yes

-- 只需实际运行所见尺寸的表项，不要求覆盖假分支的查询。
theorem trial_full (all : ∀ n, Visits (actual D M j h).2 n → get T n=some (D n)) :
    trial T M j h=(actual D M j h).1 := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih =>
    rw [actual] at all ⊢
    rw [trial]
    cases e : M h with
    | stop b => simp [e]
    | ask w =>
      cases q : parse unary w with
      | none =>
        simp only [e,q,answerD] at all ⊢
        exact ih (fun n v => all n (visit_tail v))
      | some z =>
        obtain ⟨n,k⟩ := z
        simp only [e,q,answerD] at all ⊢
        have g := all n ⟨w,by simp,k,q⟩
        simp only [g]
        exact ih (fun m v => all m (visit_tail v))

theorem trial_equiv {p : Poly} (upper : Cap D p) (lim : Limited c L (actual D M j h).2) :
    (actual D M j h).1=true ↔
      ∃ z, z<slots L (p.eval L) c ∧ Honest D (table L (p.eval L) c z) ∧
        trial (table L (p.eval L) c z) M j h=true := by
  constructor
  · intro yes
    obtain ⟨ns,small,hits⟩ := lim.2
    have u : ∀ n∈ns, n≤L ∧ D n≤p.eval L := by
      intro n hn
      obtain ⟨lo,hi⟩ := visit_bounded lim ((hits n).mp hn)
      exact ⟨hi,Nat.le_trans (upper n lo) (p.inc hi)⟩
    obtain ⟨z,hz,ok,covers⟩ := true_key small u
    exact ⟨z,hz,ok,(trial_full (D:=D) (M:=M) (j:=j) (h:=h)
      (fun n hn => covers _ ((hits n).mpr hn))).trans yes⟩
  rintro ⟨z,_,ok,t⟩
  exact trial_sound ok t

-- 真路径上的最长字长与触及尺寸数分别受多项式 q 和常数 c 约束。
-- 时钟先设为 t(size C)。所有错误回答的执行也强制截断于同一时钟。
def Reduction (D : Nat → Nat) (G : Generator) (q t : Poly) (c : Nat) :=
  ∀ C,
    let r := actual D (G C) (t.eval (size C)) []
    (SAT C ↔ r.1=true) ∧ Limited c (q.eval (size C)) r.2

theorem limited_raise {xs : List Tape} {b : Nat}
    (h : Limited c b xs) (ge : b≤L) : Limited c L xs :=
  ⟨fun w hw => Nat.le_trans (h.1 w hw) ge,h.2⟩

end SizeGate.Adaptive
#print axioms SizeGate.Adaptive.answer_ok
#print axioms SizeGate.Adaptive.trial_sound
#print axioms SizeGate.Adaptive.trial_full
#print axioms SizeGate.Adaptive.trial_equiv
