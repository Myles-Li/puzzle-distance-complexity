-- SPDX-License-Identifier: MIT
import GridVerdict

/-!
允许一个固定首步与原输出同时可选。把原根移入见证，新增的根只判断
“等于固定方向或等于原根”。全部可见位、收费和最优证书的投影保持不变。
-/
namespace Grid.Census
open Physical PuzzleLogic PuzzleLogic.Form SwitchCost
variable {n a m q : Nat} {Y : Type}

def ExtraSide (c : Bool) (S : Bits n → Y → Prop) (view : Y → Bool) :=
  fun (z : Bits n) (v : Bool × Y) => S z v.2 ∧ (v.1=c ∨ v.1=view v.2)

def subroot (n a : Nat) : PuzzleLogic.Raw n a → PuzzleLogic.Raw n (1+a)
  | none => some (.inr (leftIdx a 0))
  | some (.inl j) => some (.inl j)
  | some (.inr k) => some (.inr (rightIdx 1 k))

def flex (c : Bool) (f : Form (PuzzleLogic.Raw n a)) : Form (PuzzleLogic.Raw n (1+a)) :=
  yes (f.rename (subroot n a))
    (either (equal (atom none) (.lit c)) (equal (atom none) (atom (subroot n a none))))

theorem flex_size (c : Bool) (f : Form (PuzzleLogic.Raw n a)) :
    (flex c f).size=f.size+8 := by
  simp only [flex,yes,size,rename_size,either,equal]

theorem flex_eval (c i b : Bool) (f : Form (PuzzleLogic.Raw n a)) (w : Bits n) (u : Bits a) :
    Directed (flex c f) w (i,cat (bit b) u) ↔
      ExtraSide c (Directed f) Prod.fst w (i,b,u) := by
  let e := rawInput i w (cat (bit b) u)
  have moved : (fun j => e (subroot n a j)) = rawInput b w u := by
    funext j
    rcases j with _|⟨j|j⟩ <;>
      simp only [e,subroot,rawInput,Logic.put,leftVal,rightVal,catL,catR,bit]
  have flag : e (subroot n a none)=b := congrFun moved none
  have first : e none=i := rfl
  change eval e (flex c f) = true ↔ _
  simp only [flex,eval_yes,eval_either,eval_equal,eval_lit,eval_atom,flag,first,
    rename_eval,moved,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,ExtraSide,Directed]

def splitAux (a : Nat) (u : Bits (1+a)) := (headPart 1 a u 0,tailPart 1 a u)

theorem split_aux (a : Nat) (u : Bits (1+a)) :
    cat (bit (splitAux a u).1) (splitAux a u).2=u := by
  have eq : bit (headPart 1 a u 0)=headPart 1 a u := by
    funext j
    rw [show j=0 by exact Fin.ext (by omega)]
    rfl
  simp only [splitAux,eq,cat_both]

def flex_change (c : Bool) (f : Form (PuzzleLogic.Raw n a)) :
    Change (ExtraSide c (Directed f) Prod.fst) (Directed (flex c f)) where
  expand _ v := (v.1,cat (bit v.2.1) v.2.2)
  project _ v := (v.1,splitAux a v.2)
  good _ _ h := (flex_eval _ _ _ _ _ _).mpr h
  sound w v h := by
    apply (flex_eval c v.1 (splitAux a v.2).1 f w (splitAux a v.2).2).mp
    rw [split_aux]
    exact h

#print axioms flex_size
#print axioms flex_eval
#print axioms flex_change

def choiceLift {Z : Type} {R : Bits n → Y → Prop} {S : Bits n → Z → Prop}
    {see : Y → Bool} {view : Z → Bool} (c : Bool) (chg : Change R S)
    (forward : ∀ x v, view (chg.expand x v)=see v)
    (backward : ∀ x v, see (chg.project x v)=view v) :
    Change (ExtraSide c R see) (ExtraSide c S view) where
  expand x d := (d.1,chg.expand x d.2)
  project x d := (d.1,chg.project x d.2)
  good x _ h := ⟨chg.good x _ h.1,h.2.imp_right (fun e => e.trans (forward x _).symm)⟩
  sound x _ h := ⟨chg.sound x _ h.1,h.2.imp_right (fun e => e.trans (backward x _).symm)⟩

theorem choices {S : Bits n → Y → Prop} {view : Y → Bool} {i : Bool} {w z : Bits n}
    {d : Y} {c : Bool} :
    BestSide (ExtraSide c S view) w z (i,d) ↔ BestSide S w z d ∧ (i=c ∨ i=view d) := by
  constructor
  · rintro ⟨⟨hit,ok⟩,low⟩
    exact ⟨⟨hit,fun v b h => low v (c,b) ⟨h,.inl rfl⟩⟩,ok⟩
  rintro ⟨⟨hit,low⟩,ok⟩
  exact ⟨⟨hit,ok⟩,fun v b h => low v _ h.1⟩

def rich (c : Bool) (m q a : Nat) (f : Source m q a) :=
  Grid.direct (flex c (relay m q a f))

def loaded (c : Bool) (R : Data m q Y) := ExtraSide c (Branch R) Prod.fst

theorem rich_ok (c : Bool) (f : Source m q a) :
    Oriented (rich c m q a f) (loaded c (check (m:=m) (q:=q) f)) Prod.fst := by
  have h := (direct_ok (flex c (relay m q a f))).2
  have v := h.change (side:=Prod.fst) (flex_change c (relay m q a f))
    (fun _ _ => rfl) (fun _ _ => rfl)
  let t := choiceLift (view:=Prod.fst) (see:=Prod.fst) c (translate m q a f)
    (fun _ _ => rfl) (fun _ _ => rfl)
  exact v.change t (fun _ _ => rfl) (fun _ _ => rfl)

variable {R : Data m q Y} {P : Bits m → Prop} {c : Bool}
    {p : Panel (width m q+q)}

theorem loaded_live (h : Decides R P) (c : Bool) : Feasible (loaded c R) := by
  obtain ⟨z,d,ok⟩ := possible h
  exact ⟨z,(c,d),ok,.inl rfl⟩

theorem allowed (h : Decides R P) (g : Oriented p (loaded c R) Prod.fst)
    (w : Word m q) (i : Bool) :
    Via p.blank (Face.entry p (zeros q) w) i ↔ i=c ∨ (i=true ↔ Reads q P w) := by
  rw [Face.entry,g.via (loaded_live h _)]
  constructor
  · rintro ⟨z,⟨a,d⟩,best,e⟩
    obtain ⟨hit,side⟩ := choices.mp best
    change a=i at e
    subst a
    rcases side with eq|eq
    · exact .inl eq
    right
    rw [eq]
    exact decide_side h w z d hit
  intro ok
  obtain ⟨z,d,best⟩ := exists_best (possible h) (ticket w)
  refine ⟨z,(i,d),choices.mpr ⟨best,ok.imp_right ?_⟩,rfl⟩
  intro eq
  have iff := eq.trans (decide_side h w z d best).symm
  change i=d.1
  have rule (b j : Bool) (f : b=true ↔ j=true) : b=j := by
    cases b <;> cases j <;> simp at *
  exact rule _ _ iff

#print axioms rich
#print axioms rich_ok
#print axioms choices
#print axioms allowed

end Grid.Census
