-- SPDX-License-Identifier: MIT
import GridMatchBits

/-!
将任意含计数字、费用串及存在见证的布尔公式显式编到开关与根位。
原公式读到的根位先作为普通见证记录，再由重复码一致性决定真实的根位。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {m q a : Nat}

abbrev Source (m q a : Nat) := Form (PuzzleLogic.Raw (m+q) a)
abbrev Paper (m a : Nat) := m+(1+a)
abbrev Wire (m q a : Nat) := PuzzleLogic.Raw (width m q+q) (Paper m a)

def pack (x : Bits m) (b : Bool) (y : Bits a) : Bits (Paper m a) := cat x (cat (bit b) y)

def quoted (m q a : Nat) : Wire m q a := some (.inr (rightIdx m (leftIdx a 0)))
def original (q a : Nat) (j : Fin m) : Wire m q a := some (.inr (leftIdx (1+a) j))
def incoming (m q a : Nat) (j : Fin (width m q)) : Wire m q a := some (.inl (leftIdx q j))
def copying (m q a : Nat) (j : Fin (width m q)) : Wire m q a := original q a (source m q j)

def route (m q a : Nat) : PuzzleLogic.Raw (m+q) a → Wire m q a
  | none => quoted m q a
  | some (.inr j) => some (.inr (rightIdx m (rightIdx 1 j)))
  | some (.inl j) =>
      match (chunk m q).lookup j with
      | .inl i => original q a i
      | .inr i => some (.inl (rightIdx (width m q) i))

theorem route_eq (w : Word m q) (u : Bits q) (i : Bool) (x : Bits m) (b : Bool) (y : Bits a) :
    (fun j => rawInput i (cat w u) (pack x b y) (route m q a j)) = rawInput b (cat x u) y := by
  funext j
  rcases j with _|⟨j|j⟩
  · simp only [route,quoted,rawInput,Logic.put,rightVal,pack,catR,catL,bit]
  · rcases parts m q j with ⟨k,rfl⟩|⟨k,rfl⟩ <;>
      simp only [route,chunkL,chunkR,original,rawInput,Logic.put,pack,leftVal,rightVal,catR,catL]
  simp only [route,rawInput,Logic.put,pack,rightVal,catR]

def check (f : Source m q a) : Data m q (Bits a) :=
  fun x u b y => Directed f (cat x u) (b,y)

def relay (m q a : Nat) (f : Source m q a) : Form (Wire m q a) :=
  let g := copying m q a
  let v := incoming m q a
  yes (f.rename (route m q a))
    (yes (close g v) (equal (atom none) (yes (identical g v) (atom (quoted m q a)))))

theorem relay_size (f : Source m q a) :
    (relay m q a f).size ≤ f.size + width m q*(width m q*10+2)+width m q*4+8 := by
  have eq : (identical (copying m q a) (incoming m q a)).size ≤ width m q*4+1 :=
    each_size (k:=3) _ (fun _ => Nat.le_refl _)
  have near := close_size (copying m q a) (incoming m q a)
  simp only [relay,yes,equal,size,rename_size]
  omega

#print axioms route_eq
#print axioms relay_size

theorem relay_eval (f : Source m q a) (w : Word m q) (u : Bits q) (i : Bool)
    (x : Bits m) (b : Bool) (y : Bits a) :
    Directed (relay m q a f) (cat w u) (i,pack x b y) ↔
      Branch (check (m:=m) (q:=q) f) (cat w u) (i,x,b,y) := by
  let e := rawInput i (cat w u) (pack x b y)
  have fixed : (fun j => e (copying m q a j)) = center q x := by
    funext j
    simp only [e,copying,original,rawInput,pack,Logic.put,rightVal,catL,center_eq]
  have received : (fun j => e (incoming m q a j)) = w := by
    funext j
    simp only [e,incoming,rawInput,Logic.put,leftVal,catL]
  have flag : e (quoted m q a) = b := by
    simp only [e,quoted,rawInput,Logic.put,rightVal,pack,catR,catL,bit]
  have root : e none=i := rfl
  have equivalent : eval e (f.rename (route m q a)) = eval (rawInput b (cat x u) y) f := by
    rw [rename_eval]
    exact congrArg (fun t => eval t f) (route_eq _ _ _ _ _ _)
  change eval e (relay m q a f) = true ↔ _
  rw [branch]
  simp only [relay,eval_yes,Bool.and_eq_true,equivalent,eval_equal,eval_atom,beq_iff_eq,
    close_eval,fixed,received,flag,root,check,Directed]
  apply and_congr_right
  intro _
  have same := identical_eval e (copying m q a) (incoming m q a)
  rw [fixed,received] at same
  by_cases eq : center q x=w
  · rw [same.mpr eq]
    rw [←eq]
    simp [Allows,ham_refl]
  have no : eval e (identical (copying m q a) (incoming m q a)) = false :=
    Bool.eq_false_iff.mpr (fun h => eq (same.mp h))
  have nz : distance (center q x) w ≠ 0 := fun z => eq (ham_zero.mp z)
  rw [no,Bool.false_and,Allows]
  have rev : w ≠ center q x := Ne.symm eq
  simp only [rev,false_and,false_or]
  exact and_congr_left (fun _ => by omega)

#print axioms relay_eval


def unpack (m a : Nat) (s : Bits (Paper m a)) : Bits m × Bool × Bits a :=
  let g := tailPart m (1+a) s
  (headPart m (1+a) s,headPart 1 a g 0,tailPart 1 a g)

theorem pack_unpack (m a : Nat) (s : Bits (Paper m a)) :
    pack (unpack m a s).1 (unpack m a s).2.1 (unpack m a s).2.2=s := by
  have e (u : Bits 1) : bit (u 0)=u := by
    funext i
    rw [show i=0 by exact Fin.ext (by omega)]
    rfl
  simp only [pack,unpack,e,cat_both]

def translate (m q a : Nat) (f : Source m q a) :
    Change (Branch (check (m:=m) (q:=q) f)) (Directed (relay m q a f)) where
  expand _ d := (d.1, pack d.2.1 d.2.2.1 d.2.2.2)
  project _ d := (d.1,unpack m a d.2)
  good z d h := by
    obtain ⟨w,u,rfl⟩ : ∃ w : Word m q, ∃ u : Bits q, z=cat w u :=
      ⟨_,_,(cat_both (width m q) q z).symm⟩
    exact (relay_eval _ _ _ _ _ _ _).mpr h
  sound z d h := by
    obtain ⟨w,u,rfl⟩ : ∃ w : Word m q, ∃ u : Bits q, z=cat w u :=
      ⟨_,_,(cat_both (width m q) q z).symm⟩
    apply (relay_eval f w u d.1 (unpack m a d.2).1
      (unpack m a d.2).2.1 (unpack m a d.2).2.2).mp
    rw [pack_unpack]
    exact h

def offer (m q a : Nat) (f : Source m q a) :=
  Face.mask (Grid.direct (relay m q a f)) (zeros q)

theorem issue (f : Source m q a) {P : Bits m → Prop}
    (h : Decides (check (m:=m) (q:=q) f) P) :
    let d := offer m q a f
    d.Legal (width m q) ∧ d.n ≤ extent (width m q+q) (Paper m a) (relay m q a f).size ∧
    (∀ A, d.fill A → ∃ i, Via d.blank A i ∧ Must d.blank A i) ∧
    (∀ k, (tally d Via k ↔ Number P k) ∧ (tally d Must k ↔ Number P k)) := by
  obtain ⟨len,actual⟩ := direct_ok (relay m q a f)
  have panel := actual.change (side:=Prod.fst) (translate m q a f) (fun _ _ => rfl) (fun _ _ => rfl)
  exact ⟨Face.legal panel.complete _,len,consensus h panel,count h panel⟩

#print axioms translate
#print axioms offer
#print axioms issue

end Grid.Census
