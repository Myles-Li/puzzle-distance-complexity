-- SPDX-License-Identifier: MIT
-- 通用位首先进入原始文字表。每位一条恒真子句，未用位也会产生一个可控的连接点。
import LoopLinearGraph
namespace LoopLock.Quant
open LoopLock Network SAT Sparse
variable {q : Nat} (cs : Raw)

def taut (i : Nat) : Clause := [((i:Int),true),((i:Int),false)]

def padded : Nat → Raw
  | 0 => cs
  | j+1 => taut j :: padded j

theorem pad_length (q : Nat) : (padded cs q).length=cs.length+q := by
  induction q with
  | zero => simp [padded]
  | succ q ih => simp [padded,ih,Nat.add_assoc]

theorem pad_member (q : Nat) (c : Clause) :
    c ∈ padded cs q ↔ c ∈ cs ∨ ∃ i, i<q ∧ c=taut i := by
  induction q with
  | zero => simp [padded]; intro i h; omega
  | succ q ih =>
    rw [padded,List.mem_cons,ih]
    constructor
    · rintro (a|m|⟨i,t,h⟩)
      · exact .inr ⟨q,by omega,a⟩
      · exact .inl m
      exact .inr ⟨i,by omega,h⟩
    rintro (m|⟨i,t,a⟩)
    · exact .inr (.inl m)
    by_cases e : i=q
    · exact .inl (e ▸ a)
    exact .inr (.inr ⟨i,by omega,a⟩)

theorem pad_three (q : Nat) (h : Three cs) : Three (padded cs q) := by
  intro c m
  rcases (pad_member cs q c).mp m with a|⟨i,_,rfl⟩
  · exact h _ a
  simp [taut]

def Valid (cs : Raw) (val : Int → Bool) :=
  ∀ c, c ∈ cs → ∃ p, p∈c ∧ val p.1=p.2

theorem valid_padded (q : Nat) (val : Int → Bool) :
    Valid (padded cs q) val ↔ Valid cs val := by
  constructor
  · exact fun h c m => h c ((pad_member cs q c).mpr (.inl m))
  intro h c m
  rcases (pad_member cs q c).mp m with a|⟨i,_,rfl⟩
  · exact h _ a
  exact ⟨(i,val i),by cases val i <;> simp [taut],rfl⟩

def Accept (x : Fin q → Bool) := ∃ val : Int → Bool, (∀ i : Fin q, val i.val=x i) ∧ Valid cs val

def key (i : Fin q) := index (i.val : Int) (names (padded cs q))
theorem has_key (i : Fin q) : (i.val:Int) ∈ names (padded cs q) := by
  have t := (pad_member cs q (taut i.val)).mpr (.inr ⟨i.val,i.isLt,rfl⟩)
  exact occurs (p:=((i.val:Int),true)) t (List.mem_cons_self _ _)
theorem key_lt (i : Fin q) : key cs i < (names (padded cs q)).length :=
  index_lt (has_key cs i)
theorem key_inj {i j : Fin q} (e : key cs i=key cs j) : i=j := by
  have a : (i.val:Int)=j.val := code_inj (has_key cs i) (has_key cs j) (congrArg Int.ofNat e)
  exact Fin.ext (by omega)

def agrees (x : Fin q → Bool) (v : Truth) := ∀ i, v (key cs i)=x i

theorem locked_hits (x : Fin q → Bool) :
    Accept cs x ↔ ∃ v : Truth, agrees cs x v ∧
      ∀ j, j<(padded cs q).length → Hits v (numbered (padded cs q) j) := by
  constructor
  · rintro ⟨val,read,h⟩
    let z := padded cs q
    let v : Truth := fun i => ((names z).get? i).map val |>.getD false
    refine ⟨v,fun i => ?_,?_⟩
    · simp [v,key,z,at_index (has_key cs i),read]
    intro j hj
    obtain ⟨c,a⟩ := some_at (xs:=z) hj
    obtain ⟨p,b,t⟩ := (valid_padded cs q val).mpr h c (get_mem a)
    have u := occurs (get_mem a) b
    refine ⟨index p.1 (names z),?_⟩
    change _ ∈ numbered z j
    rw [numbered,a]
    exact List.mem_map.mpr ⟨p,b,by simp [number,v,at_index u,t]⟩
  rintro ⟨v,read,h⟩
  let z := padded cs q
  refine ⟨fun a => v (index a (names z)),read,(valid_padded cs q _).mp ?_⟩
  intro c m
  obtain ⟨i,u⟩ := h _ (index_lt m)
  have t : (parse z).has i (index c z) (v i)=true := by simpa [parse,z] using u
  obtain ⟨p,hp,e,b⟩ := (numbered_mem (at_index m) i (v i)).mp t
  exact ⟨p,hp,by dsimp only [z]; rw [e,b]⟩

end LoopLock.Quant
#print axioms LoopLock.Quant.locked_hits

