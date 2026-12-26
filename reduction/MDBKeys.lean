-- SPDX-License-Identifier: MIT
import MDBStock
/-!
从三个已有枚举表头计算实际登记次序。走线表按原始线路分组，
登记次序则先按门再按扩展的出脚排列，不能混用。
-/
namespace MDBudget.Output
open MDVisit MDJoin MDCalls MDGrid MDGrid.Tables MDFlow
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 2000
variable {A B T C : Type}

/-- 映射一个固定形状的标签。映射函数只用构造子。 -/
def tag (p : Bill (List A)) (f : A → B) :=
  p.bind (Bill.each (fun x => Bill.one (f x)))

def cat (p q : Bill (List A)) : Bill (List A) :=
  ⟨p.val++q.val,p.time+q.time+2*p.val.length+2⟩

def both (p : Bill (List A)) (q : Bill (List B)) :=
  cat (tag p (Sum.inl : A → Sum A B)) (tag q Sum.inr)

def opt (p : Bill (List A)) :=
  cat (Bill.one [none]) (tag p some)

/-- 每行至多三个标签。 -/
def fixed (xs : List A) (f : A → List B) :=
  Bill.gather (fun i => (⟨f i,4⟩ : Bill (List B))) xs

def twice (xs : List A) := fixed xs (fun x => [(x,false),(x,true)])

theorem tag_val (p : Bill (List A)) (f : A → B) :
    (tag p f).val=p.val.map f := by rw [tag,Bill.bind]; exact Bill.each_val _ _

theorem tag_time (p : Bill (List A)) (f : A → B) :
    (tag p f).time=p.time+2*p.val.length+2 := by
  rw [tag,Bill.bind]
  dsimp only
  rw [Bill.each_uniform (fun x => Bill.one (f x)) p.val 1 (fun _ _ => rfl)]
  omega

theorem both_val (p : Bill (List A)) (q : Bill (List B)) :
    (both p q).val=p.val.map Sum.inl++q.val.map Sum.inr := by
  simp only [both,cat,tag_val]

theorem both_time (p : Bill (List A)) (q : Bill (List B)) :
    (both p q).time=p.time+q.time+4*p.val.length+2*q.val.length+6 := by
  simp only [both,cat,tag_time,tag_val,List.length_map]
  omega

theorem opt_val (p : Bill (List A)) :
    (opt p).val=none::p.val.map some := by simp [opt,cat,tag_val,Bill.one]

theorem opt_time (p : Bill (List A)) :
    (opt p).time=p.time+2*p.val.length+7 := by
  simp only [opt,cat,tag_time,Bill.one,List.length_cons,List.length_nil]
  omega

theorem fixed_val (xs : List A) (f : A → List B) :
    (fixed xs f).val=DirectedTRVB.gather f xs := by
  unfold fixed
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Bill.gather,DirectedTRVB.gather,ih]

theorem fixed_time (xs : List A) (f : A → List B) (small : ∀ a,(f a).length≤3) :
    (fixed xs f).time ≤ 12*xs.length+1 :=
  Bill.gather_time (fun i => ⟨f i,4⟩) xs 4 3 (fun _ _ => Nat.le_refl _) (fun a _ => small a)

def taps (xs : List T) (ys : List C) : Bill (List (Port T C)) :=
  cat (fixed xs gatePins) (tag (twice ys) (fun x => Port.clock x.1 x.2))

theorem taps_val (xs : DirectedTRVB.Enum T) (ys : DirectedTRVB.Enum C) :
    (taps xs.seq ys.seq).val=(portEnum xs ys).seq := by
  simp only [taps,cat,tag_val,twice,fixed_val,portEnum,double]

theorem taps_time (xs : DirectedTRVB.Enum T) (ys : DirectedTRVB.Enum C) :
    (taps xs.seq ys.seq).time ≤ 18*xs.seq.length+16*ys.seq.length+6 := by
  have cap := fixed_time xs.seq (gatePins (C:=C)) (fun _ => Nat.le_refl _)
  have dbl := fixed_time ys.seq (fun x => [(x,false),(x,true)]) (fun _ => (by decide : 2≤3))
  rw [taps,cat]
  dsimp only
  rw [tag_time,twice,fixed_val,fixed_val,
      DirectedTRVB.len_gather (n:=3) (f:=gatePins (C:=C)) xs.seq (fun _ => rfl),
      DirectedTRVB.len_gather (n:=2) (f:=fun x => [(x,false),(x,true)]) ys.seq (fun _ => rfl)]
  omega


variable [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)
def keys (b : Data N) : Bill (List (Units T C (Crossing N))) :=
  both (both (Bill.one N.taps.seq) (both (Bill.one N.clocks.seq) (Bill.one b.xs)))
    (opt (both (taps N.taps.seq N.clocks.seq) (twice b.xs)))

theorem keys_ok :
    (keys N (spec N)).val=(units N).seq ∧
    (keys N (spec N)).time≤64*(size N+1) := by
  constructor
  · simp only [keys,both_val,opt_val,taps_val,twice,fixed_val,units,union,MDFlow.optional,
      spec,Bill.one,double]
  have cap := taps_time N.taps N.clocks
  have dbl := fixed_time (crossings N).seq (fun x => [(x,false),(x,true)])
    (fun _ => (by decide : 2≤3))
  have sz := keys_short N
  rw [units_size] at sz
  simp only [keys,spec,both_time,opt_time,both_val,opt_val,taps_val,twice,fixed_val,
    Bill.one,List.length_map,List.length_append,List.length_cons,port_size]
  rw [DirectedTRVB.len_gather (n:=2) (f:=fun x => [(x,false),(x,true)])
    (crossings N).seq (fun _ => rfl)]
  omega

#print axioms keys_ok


end MDBudget.Output
