-- 外层输入就是带符号文字的子句列表。变量名可以是任意整数。
import LoopSATGraph
namespace LoopLock.SAT
open LoopLock Network

abbrev Literal := Int × Bool
abbrev Clause := List Literal
abbrev Raw := List Clause
abbrev Port := Nat × Bool

def RawSat (cs : Raw) : Prop :=
  ∃ val : Int → Bool, ∀ c, c ∈ cs → ∃ p, p ∈ c ∧ val p.1=p.2

def Three (cs : Raw) : Prop := ∀ c, c ∈ cs → c.length≤3

def narrow (f : Formula) : Prop :=
  ∀ j, j<f.clauses → ∃ ps : List Port, ps.length≤3 ∧
    ∀ i d, f.has i j d=true → (i,d) ∈ ps

def names (cs : Raw) : List Int := cs.join.map Prod.fst

def number (cs : Raw) (p : Literal) : Port := (index p.1 (names cs),p.2)

def numbered (cs : Raw) (j : Nat) : List Port :=
  match cs.get? j with
  | none => []
  | some c => c.map (number cs)

def parse (cs : Raw) : Formula :=
  ⟨(names cs).length,cs.length,fun i j d => decide ((i,d) ∈ numbered cs j)⟩

theorem occurs {c : Clause} {cs : Raw} {p : Literal} (m : c ∈ cs) (e : p ∈ c) :
    p.1 ∈ names cs := by
  apply List.mem_map.mpr
  refine ⟨p,?_,rfl⟩
  induction cs with
  | nil => simp at m
  | cons i cs ih =>
    change p ∈ i ++ cs.join
    rcases List.mem_cons.mp m with eq|t
    · subst i; exact mem_cat.mpr (Or.inl e)
    · exact mem_cat.mpr (Or.inr (ih t))

theorem get_mem {α : Type} {x : α} {xs : List α} {i : Nat} (h : xs.get? i=some x) :
    x ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> cases h
  | cons y ys ih =>
    cases i with
    | zero => change some y=some x at h; cases h; exact List.mem_cons_self _ _
    | succ i => exact List.mem_cons.mpr (Or.inr (ih (i:=i) h))

theorem numbered_mem {cs : Raw} {c : Clause} {j : Nat} (e : cs.get? j=some c)
    (i : Nat) (d : Bool) :
    (parse cs).has i j d=true ↔ ∃ p, p ∈ c ∧ index p.1 (names cs)=i ∧ p.2=d := by
  simp [parse,numbered,e,List.mem_map,number]

theorem parse_narrow {cs : Raw} (h : Three cs) : narrow (parse cs) := by
  intro j hj
  obtain ⟨c,e⟩ := some_at (xs:=cs) hj
  refine ⟨c.map (number cs),by rw [List.length_map]; exact h _ (get_mem e),?_⟩
  intro i d t
  simpa [parse,numbered,e] using t

-- 按第一次出现位置压缩变量名。重复变量只会留下不用的编号，见证赋值不会分裂。
theorem parse_sat (cs : Raw) : Sat (parse cs) ↔ RawSat cs := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun a => x (index a (names cs)),?_⟩
    intro c m
    obtain ⟨i,_,u⟩ := h _ (index_lt m)
    obtain ⟨p,hp,a,b⟩ := (numbered_mem (at_index m) i (x i)).mp u
    exact ⟨p,hp,by dsimp only; rw [a,b]⟩
  · rintro ⟨val,h⟩
    let x := fun i => ((names cs).get? i).map val |>.getD false
    refine ⟨x,?_⟩
    intro j hj
    obtain ⟨c,e⟩ := some_at (xs:=cs) hj
    have m := get_mem e
    obtain ⟨p,hp,a⟩ := h c m
    have z := occurs m hp
    refine ⟨_,index_lt z,(numbered_mem e _ _).mpr ⟨p,hp,rfl,?_⟩⟩
    simp [x,at_index z,a]

theorem name_bound {cs : Raw} (h : Three cs) : (names cs).length≤3*cs.length := by
  rw [names,List.length_map]
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have a := h _ (List.mem_cons_self _ _)
    have b := ih (fun i m => h i (List.mem_cons.mpr (Or.inr m)))
    change (c++cs.join).length ≤ _
    rw [List.length_append,List.length_cons]
    omega

#print axioms parse_sat
#print axioms parse_narrow
#print axioms name_bound
end LoopLock.SAT
