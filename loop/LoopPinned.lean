-- 新叶必在端点。用读回首尾和删去两个叶的操作给出定向 Hamilton 解的双射。
import LoopLeaves
namespace LoopLock.Counting
open LoopLock.Compare

variable {vs xs ys pi : List Int} {es : List Slot} {p q a b : Int}

def pin (p q : Int) (xs : List Int) := p::(xs++[q])

theorem pin_inj (e : pin p q xs=pin p q ys) : xs=ys :=
  List.append_cancel_right (List.cons.inj e).2

theorem pin_rev (p q : Int) (xs : List Int) : (pin p q xs).reverse=pin q p xs.reverse := by
  simp [pin,List.reverse_append]

theorem rev_order_iff : Order vs xs.reverse ↔ Order vs xs := by
  constructor
  · intro z
    simpa using order_comp z (reverse_order z.diff)
  · exact fun z => order_comp z (reverse_order z.diff)

theorem rev_path_iff : path es xs.reverse ↔ path es xs := by
  rw [←pieces_one,pieces_flip,pieces_one]

theorem pin_order (d : Ends vs es a b p q) :
    Order (p::q::vs) (pin p q xs) ↔ Order vs xs := by
  have h := d.graph.points
  have r := head_cut h (List.mem_cons_self p _) (xs++[q])
  have u := head_cut h.2 (List.mem_cons_self q _) xs.reverse
  simp only [cut,if_pos rfl] at r u
  unfold pin
  rw [r,←rev_order_iff,List.reverse_append]
  change Order (q::vs) (q::xs.reverse) ↔ Order vs xs
  exact u.trans rev_order_iff

theorem leaf_end (t : path es xs) (d : distinct xs) (m : p∈xs)
    (only : ∀ i, adjacent es p i → i=a) :
    (∃ us, xs=p::us) ∨ (∃ us, xs=us++[p]) := by
  induction xs with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp m with e|e
    · subst r; exact Or.inl ⟨_,rfl⟩
    right
    have c : path es rs := by
      cases rs with
      | nil => contradiction
      | cons j js => exact t.2
    rcases ih c d.2 e with ⟨us,rfl⟩|⟨us,rfl⟩
    · cases us with
      | nil => exact ⟨[r],rfl⟩
      | cons j js =>
        have u := only r (Or.symm t.1)
        have z := only j t.2.1
        have eq := u.trans z.symm
        exact False.elim (d.1 (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl eq)))))
    · exact ⟨r::us,rfl⟩

theorem oriented (d : Ends vs es a b p q) (o : Order (p::q::vs) pi)
    (h : path (aug es a b p q) pi) : (∃ xs, pi=pin p q xs) ∨ (∃ xs, pi.reverse=pin p q xs) := by
  have m := (o.members p).mpr (List.mem_cons_self _ _)
  have k := (o.members q).mpr (List.mem_cons.mpr (Or.inr (List.mem_cons_self _ _)))
  have l := leaf_end h o.diff m (fun _ => (d.only_left _).mp)
  have r := leaf_end h o.diff k (fun _ => (d.only_right _).mp)
  have sep := d.apart
  rcases l with ⟨us,e⟩|⟨us,e⟩ <;> rcases r with ⟨ws,f⟩|⟨ws,f⟩
  · exact False.elim (sep (List.cons.inj (e.symm.trans f)).1)
  · left
    subst pi
    cases ws with
    | nil => exact False.elim (sep (List.cons.inj f).1)
    | cons j js => exact ⟨js,congrArg (List.cons p) (List.cons.inj f).2⟩
  · right
    subst pi
    cases us with
    | nil => exact False.elim (sep (List.cons.inj f).1)
    | cons j js =>
      have e : j=q := (List.cons.inj f).1
      subst j
      exact ⟨js.reverse,pin_rev q p js⟩
  · have e' := congrArg List.reverse (e.symm.trans f)
    rw [List.reverse_append,List.reverse_append] at e'
    exact False.elim (sep (List.cons.inj e').1)

def StartsAt (a : Int) (xs : List Int) := ∃ t, xs=a::t

theorem path_of_leaf (only : ∀ i, adjacent es p i ↔ i=a) (nz : xs≠[]) :
    path es (p::xs) ↔ path es xs ∧ StartsAt a xs := by
  cases xs with
  | nil => contradiction
  | cons i is =>
    simp only [path,chain,only,StartsAt,List.cons.injEq]
    constructor
    · rintro ⟨e,t⟩
      exact ⟨t,is,e,rfl⟩
    · rintro ⟨t,j,e,_⟩
      exact ⟨e,t⟩

def Between (vs : List Int) (es : List Slot) (a b : Int) (xs : List Int) : Prop :=
  Order vs xs ∧ path es xs ∧ StartsAt a xs ∧ StartsAt b xs.reverse

def HamiltonOrder (vs : List Int) (es : List Slot) (xs : List Int) : Prop :=
  Order vs xs ∧ path es xs

theorem pinned_iff (d : Ends vs es a b p q) :
    HamiltonOrder (p::q::vs) (aug es a b p q) (pin p q xs) ↔ Between vs es a b xs := by
  unfold HamiltonOrder Between
  rw [pin_order d]
  by_cases z : Order vs xs
  · have m := (z.members a).mpr d.left
    have nz : xs ≠ [] := by intro e; subst xs; contradiction
    have k : xs++[q]≠[] := by simp
    have t : xs.reverse≠[] := fun e => nz (List.reverse_eq_nil_iff.mp e)
    have eq : StartsAt a (xs++[q]) ↔ StartsAt a xs := by
      cases xs with
      | nil => contradiction
      | cons i is => simp [StartsAt]
    have f : path (aug es a b p q) xs ↔ path es xs := by
      rw [←pieces_one,←pieces_one,pieces_eq (es:=aug es a b p q) (fs:=es)
        (fun i j u v => d.old i j ((z.members i).mp u) ((z.members j).mp v))]
    have bnd : path (aug es a b p q) (xs++[q]) ↔ path es xs ∧ StartsAt b xs.reverse := by
      rw [←rev_path_iff,List.reverse_append]
      change path (aug es a b p q) (q::xs.reverse) ↔ _
      rw [path_of_leaf d.only_right t,rev_path_iff,f]
    unfold pin
    rw [path_of_leaf d.only_left k,bnd,eq]
    simp only [and_assoc,and_left_comm,and_comm]
  · simp [z]

#print axioms oriented
#print axioms pinned_iff
end LoopLock.Counting
