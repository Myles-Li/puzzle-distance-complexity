-- SPDX-License-Identifier: MIT
import MDTwinCircuit
import MDFParsimonious
/-!
接受集是三支不相交的和。每个旧输入从公开半边贡献一个接受串。
原电路回答真的输入再各贡献两个。
-/
namespace MDFlow.Boolean.Twin
open DirectedTRVB MDFlow.Bip
variable {I : Type} {q : Nat}

theorem image (s b : Bool) {P : (I → Bool) → Prop} {k : Nat} (c : Card P k) :
    Card (fun z : Label I → Bool => z none=s ∧ z (some none)=b ∧ P (original z)) k := by
  apply transfer c (input s b) original
  · intro x t
    exact ⟨⟨rfl,rfl,t⟩,rfl⟩
  rintro z ⟨e,f,t⟩
  exact ⟨t,by rw [←e,←f,unpack]⟩

theorem combine {A : Type} {P Q : A → Prop} {k m : Nat} (u : Card P k) (v : Card Q m)
    (sep : ∀ z,P z → Q z → False) : Card (fun z => P z ∨ Q z) (k+m) := by
  obtain ⟨xs,h,p,rfl⟩ := u
  obtain ⟨ys,i,q,rfl⟩ := v
  refine ⟨xs++ys,apart_join h i (fun z a b => sep z ((p z).mp a) ((q z).mp b)),?_,
    List.length_append _ _⟩
  intro z
  rw [mem_plus,p,q]

variable [DecidableEq I] (D : Circuit I q) (h : D.Ordered)

theorem tally :
    (select D).number=2^D.inputs.seq.length+2*D.number := by
  have all : Card (fun _ : I → Bool => True) (2^D.inputs.seq.length) :=
    ⟨(allBits D.inputs).seq,(allBits D.inputs).clean,
      fun _ => iff_of_true ((allBits D.inputs).every _) trivial,bits_len D.inputs.seq⟩
  have a := image false true all
  have b := image true false D.card
  have c := image true true D.card
  have t := combine b c (by
    rintro z ⟨_,u,_⟩ ⟨_,v,_⟩
    exact Bool.noConfusion (u.symm.trans v))
  have s := combine a t (by
    rintro z ⟨u,_⟩ (⟨v,_⟩|⟨v,_⟩) <;> exact Bool.noConfusion (u.symm.trans v))
  have eq : (fun z => (select D).accepts z=true)=
      (fun z : Label I → Bool =>
        (z none=false ∧ z (some none)=true ∧ True) ∨
        (z none=true ∧ z (some none)=false ∧ D.accepts (original z)=true) ∨
        (z none=true ∧ z (some none)=true ∧ D.accepts (original z)=true)) := by
    funext z
    rw [answer D h]
    cases z none <;> cases z (some none) <;> simp
  apply Card.unique (select D).card
  rw [eq,show 2*D.number=D.number+D.number by omega]
  exact s

theorem total_bound : D.number≤2^D.inputs.seq.length := by
  obtain ⟨xs,h,_,rfl'⟩ := D.card
  rw [←rfl',←bits_len D.inputs.seq]
  exact distinct_le h (fun x _ => (allBits D.inputs).every x)

theorem margin :
    let M := (select D).number
    let T := 2^(select D).inputs.seq.length
    4*M≥T ∧ 4*M≤3*T ∧ (T<2*M ↔ 2^D.inputs.seq.length<2*D.number) := by
  have t := total_bound D
  dsimp only
  rw [tally D h,size,Nat.pow_succ,Nat.pow_succ]
  omega

#print axioms tally
#print axioms margin
end MDFlow.Boolean.Twin
