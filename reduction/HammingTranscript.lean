-- SPDX-License-Identifier: MIT
import HammingCommon
import HammingPrograms

/-! 将自适应 NP 询问的任意一位输出写入所有最优解的首步。
    答案只在正确性证明中出现。备用赋值保证两个首步都有合法解。 -/
namespace PuzzleLogic
open SwitchCost Form
variable {a k t m : Nat}

abbrev ChoiceWidth (k : Nat) := maxAnswer k+1

theorem choice_width (k : Nat) : ChoiceWidth k = 2^k := by
  unfold ChoiceWidth maxAnswer
  have : 0<2^k := Nat.pow_pos (by decide)
  omega

def choiceForm (p : Questions (Fin a) Empty k) (out : Bits k → Bool) :
    Form (Raw (ChoiceWidth k) (HistSize k a)) :=
  let answers := answerTable
    (fun j => (some (.inr (leftIdx (a*k) j)) : Raw (ChoiceWidth k) (HistSize k a))) out
  let run := (npNet p).rename (fun v => some (bothMap (leftIdx 1) id v))
  let last := atom (some (.inl (rightIdx (maxAnswer k) 0)))
  let backup := each (fun i => atom (some (.inl i)))
  either backup (yes (neg last) (yes run (equal (atom none) answers)))

theorem select_shape {I J : Type} (u : Form I) (v : Form J) (w : Form I)
    (g : J → I) (i j : I) :
    (either u (yes (neg (atom j)) (yes (v.rename g) (equal (atom i) w)))).size =
      u.size + v.size + w.size + 8 := by
  simp only [either,yes,neg,equal,size,rename_size]
  omega

theorem choice_size (p : Questions (Fin a) Empty k) (out : Bits k → Bool) (tst : TreeBound t p) :
    (choiceForm p out).size ≤ NPSize k t+TableSize k+2*ChoiceWidth k+9 := by
  have u := npNet_size p tst
  have v := table_size
    (fun j => (some (.inr (leftIdx (a*k) j)) : Raw (ChoiceWidth k) (HistSize k a))) out
  have w := each_size (n:=ChoiceWidth k) (k:=1)
    (fun i => atom (some (.inl i) : Raw (ChoiceWidth k) (HistSize k a))) (fun _ => Nat.le_refl _)
  unfold choiceForm
  rw [select_shape]
  omega

theorem choice_iff (p : Questions (Fin a) Empty k) (out : Bits k → Bool)
    (q : Bits (ChoiceWidth k)) (i : Bool) (x : Bits (HistSize k a)) :
    Directed (choiceForm p out) q (i,x) ↔ q=ones _ ∨
      tailPart (maxAnswer k) 1 q 0=false ∧
      Holds (npNet p) (headPart (maxAnswer k) 1 q) x ∧ i=out (proposed k a x) := by
  have same : (fun v => rawInput i q x (some (bothMap (leftIdx 1) id v)))=
      labels (headPart (maxAnswer k) 1 q) x := by
    funext v
    cases v <;> rfl
  have alt : (∀ j : Fin (ChoiceWidth k), rawInput i q x (some (.inl j))=true) ↔ q=ones _ :=
    ⟨fun h => funext h,fun e j => congrFun e j⟩
  simp only [Directed,choiceForm,eval_yes,eval_either,eval_neg,eval_equal,eval_atom,
    rename_eval,same,table_eval, Bool.or_eq_true,Bool.and_eq_true,each_eval,alt,
    show rawInput i q x none=i from rfl,
    show rawInput i q x (some (.inl (rightIdx (maxAnswer k) 0)))=
      tailPart (maxAnswer k) 1 q 0 from rfl]
  simp only [beq_iff_eq]
  cases tailPart (maxAnswer k) 1 q 0 <;> simp <;> rfl

theorem cost_all (m : Nat) : distance (zeros m) (ones m)=m := by
  have eq : ones m=unary m m := by funext i; simp [ones,unary,i.isLt]
  rw [eq,ham_unary (Nat.le_refl _)]

theorem cost_regular (q : Bits (m+1)) (last : tailPart m 1 q 0=false) :
    distance (zeros _) q=distance (zeros _) (headPart m 1 q) := by
  have z : cat (zeros m) zero1=zeros _ := by
    funext i
    rcases parts m 1 i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp [zeros,zero1,bit]
  have e : tailPart m 1 q=zero1 := (bit_ext _).trans (congrArg bit last)
  have h := distance_cat (zeros m) (headPart m 1 q) zero1 (tailPart m 1 q)
  rw [z,cat_both,e,ham_refl] at h
  exact h


noncomputable def bestCost (p : Questions (Fin a) Empty k) :=
  maxAnswer k-rank (honest (npTree p))

theorem choice_upper (p : Questions (Fin a) Empty k) (out : Bits k → Bool) :
    ∃ q x, Directed (choiceForm p out) q (out (honest (npTree p)),x) ∧
      distance (zeros _) q=bestCost p := by
  obtain ⟨u,ok⟩ := honest_supported (npTree p) (zeros a) ()
  let x := pack (honest (npTree p)) u
  let code := unary (maxAnswer k) (bestCost p)
  let q := cat code zero1
  have last : tailPart (maxAnswer k) 1 q 0=false := by rw [cat_tail]; rfl
  refine ⟨q,x,(choice_iff _ _ _ _ _).mpr (Or.inr ⟨last,?_,?_⟩),?_⟩
  · rw [cat_head,npNet_iff,price]
    simp only [fromPacked,x,unpackZ,unpackU]
    exact ⟨(positive_supported _ _).mpr ok,rfl⟩
  · rw [unpackZ]
  rw [cost_regular _ last,cat_head]
  exact ham_unary (show bestCost p≤maxAnswer k from Nat.sub_le _ _)

theorem choice_lower (p : Questions (Fin a) Empty k) (out : Bits k → Bool)
    {q : Bits (ChoiceWidth k)} {i : Bool} {x : Bits (HistSize k a)}
    (h : Directed (choiceForm p out) q (i,x)) :
    bestCost p≤distance (zeros _) q ∧
      (distance (zeros _) q=bestCost p → i=out (honest (npTree p))) := by
  rcases (choice_iff _ _ _ _ _).mp h with rfl|⟨last,yes,j⟩
  · rw [cost_all]
    unfold bestCost ChoiceWidth
    omega
  obtain ⟨ok,code⟩ := (npNet_iff _ _ _).mp yes
  rw [cost_regular _ last,code,ham_unary
    (show reversedRank (fromPacked k a x)≤maxAnswer k from Nat.sub_le _ _)]
  refine ⟨(transcriptMin (npTree p) (zeros a)).2 _ ok,?_⟩
  intro eq
  change maxAnswer k-rank (proposed k a x)=maxAnswer k-rank (honest (npTree p)) at eq
  have same : rank (proposed k a x)=rank (honest (npTree p)) := by
    have := rank_le (proposed k a x)
    have := rank_le (honest (npTree p))
    omega
  have e := congrArg (unrank k) same
  rw [unrank_rank,unrank_rank] at e
  exact j.trans (congrArg out e)


theorem choice_backup (p : Questions (Fin a) Empty k) (out : Bits k → Bool) (i : Bool) :
    Directed (choiceForm p out) (ones _) (i,zeros _) :=
  (choice_iff _ _ _ _ _).mpr (Or.inl rfl)

theorem choice_nearest (p : Questions (Fin a) Empty k) (out : Bits k → Bool) :
    Nearest (Directed (choiceForm p out)) (zeros _) (bestCost p) := by
  obtain ⟨q,x,ok,len⟩ := choice_upper p out
  exact ⟨⟨q,_,ok,len⟩,fun _ _ g => (choice_lower p out g).1⟩

theorem actualDirection (p : Questions (Fin a) Empty k) (out : Bits k → Bool)
    (d : Steering (choiceForm p out)) :
    let u := d.panel
    let A := u.board (zeros _)
    let bit := out (honest (npTree p))
    Exact u.rule A (u.base+2*bestCost p) ∧
    (∀ i, ∃ w, u.rule.valid A w ∧ Starts w i ∧ w.length=u.base+2*ChoiceWidth k) ∧
    (∀ w, Optimal u.rule A w → OnlySide u.blank w bit) ∧
    (∀ i, Via u.blank A i ↔ i=bit) ∧ (∀ i, Must u.blank A i ↔ i=bit) := by
  let u := d.panel
  let A := u.board (zeros _)
  let b := out (honest (npTree p))
  have feas : Feasible (Directed (choiceForm p out)) :=
    ⟨_,_,choice_backup p out false⟩
  have cost : Exact u.rule A (u.base+2*bestCost p) :=
    ((d.ordinaryEmbed feas).exact feas (zeros _) _).mpr (choice_nearest p out)
  have all (w : List (Physical.Pos d.side)) (opt : Optimal u.rule A w) :
      OnlySide u.blank w b := by
    obtain ⟨q,⟨j,x⟩,v,e,side,_⟩ := d.decode feas (zeros _) w opt
    have len : w.length=d.base+2*bestCost p := (cost.optimal opt.1).mp opt
    have eq : j=b := (choice_lower p out v).2 (by omega)
    exact eq ▸ side
  obtain ⟨w,ok,shortest⟩ := cost.value
  have opt := (cost.optimal ok).mpr shortest
  refine ⟨cost,?_,all,?_,?_⟩
  · intro i
    obtain ⟨v,g,len,start⟩ := d.create (zeros _) _ _ (choice_backup p out i)
    rw [cost_all] at len
    exact ⟨v,g,start,len⟩
  · intro i
    constructor
    · rintro ⟨v,g,k⟩
      exact k.unique (all v g).starts
    rintro rfl
    exact ⟨w,opt,(all w opt).starts⟩
  intro i
  constructor
  · intro g
    exact (g.2 w opt).unique (all w opt).starts
  rintro rfl
  exact ⟨⟨w,ok⟩,fun v g => (all v g).starts⟩

#print axioms choice_size
#print axioms choice_iff
#print axioms choice_nearest
#print axioms actualDirection

end PuzzleLogic
