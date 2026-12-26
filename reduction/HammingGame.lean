-- SPDX-License-Identifier: MIT
import HammingProtect

/-! §7.3 不同轮次的开关分配。第一个量词和相邻量词可由无效选择位统一。 -/
namespace PuzzleLogic
open SwitchCost
variable {P W : Type} {r : Rules P W} {s K : Nat}

/-- true 表示希望短解存在的玩家行动，false 是对手。 -/
def quantified : {s : Nat} → Bits s → (Bits s → Prop) → Prop
  | 0,_,f => f (zeros 0)
  | _+1,t,f =>
    if t 0 then ∃ b, quantified (restVec t) (fun x => f (pushVec b x))
    else ∀ b, quantified (restVec t) (fun x => f (pushVec b x))

/-- 每轮先手确定一位，后手再确定一位，后手看得见前一位。 -/
def alternating : (s : Nat) → (Bits s → Bits s → Prop) → Prop
  | 0,f => f (zeros 0) (zeros 0)
  | n+1,f => ∃ a, ∀ b, alternating n (fun x y => f (pushVec a x) (pushVec b y))

def mergeRoles (t x y : Bits s) : Bits s := fun i => if t i then x i else y i

theorem role_push (t : Bits (s+1)) (a b : Bool) (x y : Bits s) :
    mergeRoles t (pushVec a x) (pushVec b y) =
    pushVec (if t 0 then a else b) (mergeRoles (restVec t) x y) := by
  funext i
  exact Fin.cases rfl (fun _ => by simp [mergeRoles,pushVec,restVec]) i

theorem addDummy (t : Bits s) (f : Bits s → Prop) :
    alternating s (fun x y => f (mergeRoles t x y)) ↔ quantified t f := by
  induction s with
  | zero =>
    have eq : mergeRoles t (zeros 0) (zeros 0)=zeros 0 := funext fun i => Fin.elim0 i
    simp [alternating,quantified,eq]
  | succ n ih =>
    rw [alternating,quantified]
    cases v : t 0 <;> simp only [role_push,v,if_true,Bool.false_eq_true,if_false]
    · constructor
      · rintro ⟨_,h⟩ b
        exact (ih (restVec t) (fun x => f (pushVec b x))).mp (h b)
      intro h
      exact ⟨false,fun b => (ih (restVec t) (fun x => f (pushVec b x))).mpr (h b)⟩
    constructor
    · rintro ⟨a,h⟩
      exact ⟨a,(ih (restVec t) (fun x => f (pushVec a x))).mp (h false)⟩
    rintro ⟨a,h⟩
    exact ⟨a,fun _ => (ih (restVec t) (fun x => f (pushVec a x))).mpr h⟩

theorem alternating_congr (f g : Bits s → Bits s → Prop)
    (eq : ∀ x y, f x y ↔ g x y) : alternating s f ↔ alternating s g := by
  have same : f=g := funext fun x => funext fun y => propext (eq x y)
  rw [same]

def gameBody (t : Bits s) (f : Bits s → Prop) (w : Bits (s+s)) (_ : Unit) :=
  f (mergeRoles t (headPart s s w) (tailPart s s w))

theorem strategy (t : Bits s) (f : Bits s → Prop)
    {b : Bits ((s+s)+1) → P} (a : Embed r (safe (gameBody t f)) K b) :
    alternating s (fun x y => Within r (b (cmd (cat x y))) K) ↔ quantified t f := by
  rw [←addDummy t f]
  apply alternating_congr
  intro x y
  rw [safeThreshold a ()]
  simp [gameBody]

/-- 若叶值可以按输入串判定，下面的递归每层只展开两个分支。
    左右分支都可用同一组可重写的位置存放当前前缀。 -/
def dfs : {s : Nat} → Bits s → (Bits s → Bool) → Bool
  | 0,_,check => check (zeros 0)
  | _+1,t,check =>
    let first := dfs (restVec t) (fun x => check (pushVec false x))
    let second := dfs (restVec t) (fun x => check (pushVec true x))
    if t 0 then first || second else first && second

theorem every_bool {p : Bool → Prop} : (∀ b, p b) ↔ p false ∧ p true :=
  ⟨fun h => ⟨h false,h true⟩, fun h b => by cases b; exact h.1; exact h.2⟩

theorem some_bool {p : Bool → Prop} : (∃ b, p b) ↔ p false ∨ p true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact .inl h
    exact .inr h
  exact fun d => Or.elim d (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem dfs_value (t : Bits s) (check : Bits s → Bool) :
    dfs t check=true ↔ quantified t (fun x => check x=true) := by
  induction s with
  | zero => rfl
  | succ n ih =>
    rw [dfs,quantified]
    cases t 0 <;> simp [ih,every_bool,some_bool]

/-- 一个可达盘的长度阈值，用所有长度至多 L 的目标动作串列表的逐项枚举表示。 -/
def shortWords {A : Type} (letters : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => [] :: letters.bind (fun a => (shortWords letters k).map (List.cons a))

theorem inBind {A B : Type} (f : A → List B) (l : List A) (v : B) :
    v ∈ l.bind f ↔ ∃ a, a ∈ l ∧ v ∈ f a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    change v ∈ f a ++ l.bind f ↔ ∃ b, b ∈ a::l ∧ v ∈ f b
    rw [in_join,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨z,t,u⟩)
      · exact ⟨a,.inl rfl,h⟩
      exact ⟨z,.inr t,u⟩
    rintro ⟨z,h,t⟩
    rcases h with rfl | v
    · exact .inl t
    exact .inr ⟨z,v,t⟩

theorem words_upto {A : Type} (letters : List A) (all : ∀ a, a∈letters)
    (k : Nat) (w : List A) : w∈shortWords letters k ↔ w.length≤k := by
  induction k generalizing w with
  | zero => cases w <;> simp [shortWords]
  | succ k ih =>
    cases w with
    | nil => simp [shortWords]
    | cons a w =>
      rw [shortWords,List.mem_cons]
      simp [inBind,ih,all]

/-- 逐层尝试下一步，不分配 shortWords 指数长度的数组。 -/
def scanBounded {A : Type} (letters : List A) : Nat → (List A → Bool) → Bool
  | 0,check => check []
  | k+1,check => check [] ||
       letters.any (fun a => scanBounded letters k (fun w => check (a::w)))

theorem scanCorrect {A : Type} (letters : List A) (all : ∀ a, a∈letters)
    (k : Nat) (check : List A → Bool) :
    scanBounded letters k check=true ↔ ∃ w, w.length≤k ∧ check w=true := by
  induction k generalizing check with
  | zero => simp [scanBounded,List.length_eq_zero]
  | succ k ih =>
    simp only [scanBounded,Bool.or_eq_true,List.any_eq_true,ih]
    constructor
    · rintro (h | ⟨a,_,w,z,h⟩)
      · exact ⟨[],Nat.zero_le _,h⟩
      exact ⟨a::w,Nat.succ_le_succ z,h⟩
    rintro ⟨w,z,h⟩
    cases w with
    | nil => exact .inl h
    | cons a w => exact .inr ⟨a,all _,w,Nat.le_of_succ_le_succ z,h⟩

theorem boundedCorrect {A : Type} {rule : Rules P (List A)} {L : Nat} (p : P)
    (cap : Cap rule L) (size : ∀ w, rule.size w=w.length)
    (letters : List A) (all : ∀ a, a ∈ letters) (check : List A → Bool)
    (spec : ∀ w, check w=true ↔ rule.valid p w) :
    scanBounded letters (min K L) check=true ↔ Within rule p K := by
  rw [scanCorrect letters all,Within.limit cap]
  constructor
  · rintro ⟨w,l,h⟩
    exact ⟨w,(spec w).mp h,by rw [size];omega,by rw [size];omega⟩
  rintro ⟨w,h,l,k⟩
  rw [size] at l k
  exact ⟨w,by omega,(spec w).mpr h⟩

#print axioms scanCorrect
#print axioms boundedCorrect
#print axioms addDummy
#print axioms strategy
#print axioms dfs_value
#print axioms words_upto
end PuzzleLogic
