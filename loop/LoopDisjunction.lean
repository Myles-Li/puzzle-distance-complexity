-- 两个原始三文字公式作析取。一个选择变量，原变量改名，每个不同的守卫子句有一位辅助变量。
import LoopComparePacked
import LoopPairPacked
namespace LoopLock.Query
open LoopLock.SumGraph LoopLock.Network
open LoopLock.SAT (Literal Clause Raw Three RawSat)

abbrev Assignment := Int → Bool
abbrev Row := Bool × Clause

def hit (f : Assignment) (c : Clause) : Prop := ∃ p, p ∈ c ∧ f p.1=p.2
def guarded (d : Bool) (f : Assignment) (ts : List Row) : Prop :=
  ∀ t, t ∈ ts → d=t.1 ∨ hit f t.2

def head : Clause → Clause
  | [] => []
  | p::_ => [p]
def tail : Clause → Clause
  | [] => []
  | _::cs => cs

def key := tag false 0
def aux (ts : List Row) (t : Row) := tag false ((index t ts : Int)+1)
def leftC (ts : List Row) (t : Row) : Clause :=
  (key,t.1)::(aux ts t,true)::(head t.2).map (renameLit true)
def rightC (ts : List Row) (t : Row) : Clause :=
  (aux ts t,false)::(tail t.2).map (renameLit true)
def build (ts : List Row) : Raw :=
  ts.map (leftC ts) ++ ts.map (rightC ts)

def guardList (x y : Raw) : List Row :=
  x.map (fun c => (true,c)) ++ y.map (fun c => (false,c))
def disj (x y : Raw) := build (guardList x y)

theorem hit_cons (f : Assignment) (c : Clause) (a : Int) (b : Bool) :
    hit f ((a,b)::c) ↔ f a=b ∨ hit f c := by
  constructor
  · rintro ⟨p,m,e⟩
    rcases List.mem_cons.mp m with h|h
    · subst p; exact Or.inl e
    · exact Or.inr ⟨p,h,e⟩
  · rintro (e|⟨p,m,e⟩)
    · exact ⟨_,List.mem_cons_self _ _,e⟩
    · exact ⟨p,List.mem_cons.mpr (Or.inr m),e⟩

theorem hit_split (f : Assignment) (c : Clause) :
    hit f c ↔ hit f (head c) ∨ hit f (tail c) := by
  have e : head c++tail c=c := by cases c <;> rfl
  constructor
  · rintro ⟨p,m,h⟩
    rw [←e] at m
    exact (mem_cat.mp m).elim (fun t => Or.inl ⟨p,t,h⟩) (fun t => Or.inr ⟨p,t,h⟩)
  · rintro (⟨p,m,h⟩|⟨p,m,h⟩)
    · exact ⟨p,by rw [←e]; exact mem_cat.mpr (Or.inl m),h⟩
    · exact ⟨p,by rw [←e]; exact mem_cat.mpr (Or.inr m),h⟩

theorem hit_rename (g : Assignment) (c : Clause) :
    hit g (c.map (renameLit true)) ↔ hit (fun j => g (tag true j)) c := by
  constructor
  · rintro ⟨p,m,e⟩
    obtain ⟨q,t,a⟩ := List.mem_map.mp m
    subst p
    exact ⟨q,t,e⟩
  · rintro ⟨q,m,e⟩
    exact ⟨_,List.mem_map.mpr ⟨q,m,rfl⟩,e⟩

open Classical in
theorem build_sat (ts : List Row) :
    RawSat (build ts) ↔ ∃ d f, guarded d f ts := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨g key,fun j => g (tag true j),?_⟩
    intro t m
    have a : hit g (leftC ts t) :=
      h _ (mem_cat.mpr (Or.inl (List.mem_map.mpr ⟨t,m,rfl⟩)))
    have b : hit g (rightC ts t) :=
      h _ (mem_cat.mpr (Or.inr (List.mem_map.mpr ⟨t,m,rfl⟩)))
    rw [leftC,hit_cons,hit_cons,hit_rename] at a
    rw [rightC,hit_cons,hit_rename] at b
    rw [hit_split]
    rcases a with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (b.resolve_left (by rw [h]; decide)))
    · exact Or.inr (Or.inl h)
  · rintro ⟨d,f,h⟩
    let g : Assignment := fun i =>
      if color i then f (raw i)
      else if raw i=0 then d else
        match ts.get? ((raw i-1).toNat) with
        | none => false
        | some t => decide (hit f (tail t.2))
    have k : g key=d := by simp [g,key,tag_color,tag_raw]
    have v : (fun i => g (tag true i))=f := by
      funext i; simp [g,tag_color,tag_raw]
    have u : ∀ t, t ∈ ts → g (aux ts t)=decide (hit f (tail t.2)) := by
      intro t m
      have ne : (index t ts : Int)+1≠0 := by omega
      simp [g,aux,tag_color,tag_raw,ne,at_index m]
    refine ⟨g,?_⟩
    intro c m
    change hit g c
    rcases mem_cat.mp m with a|b
    · obtain ⟨t,mt,e⟩ := List.mem_map.mp a
      subst c
      rw [leftC,hit_cons,hit_cons,hit_rename,v,k,u t mt]
      rcases h t mt with ok|ok
      · exact Or.inl ok
      · rcases (hit_split _ _).mp ok with r|r
        · exact Or.inr (Or.inr r)
        · exact Or.inr (Or.inl (decide_eq_true r))
    · obtain ⟨t,mt,e⟩ := List.mem_map.mp b
      subst c
      rw [rightC,hit_cons,hit_rename,v,u t mt]
      by_cases b : hit f (tail t.2)
      · exact Or.inr b
      · exact Or.inl (decide_eq_false b)

#print axioms build_sat
end LoopLock.Query

namespace LoopLock.Query
open LoopLock.SumGraph LoopLock.Network
open LoopLock.SAT (Literal Clause Raw Three RawSat)

theorem disj_sat (x y : Raw) : RawSat (disj x y) ↔ RawSat x ∨ RawSat y := by
  rw [disj,build_sat]
  constructor
  · rintro ⟨d,f,h⟩
    cases d with
    | false =>
      refine Or.inl ⟨f,?_⟩
      intro c m
      exact (h (true,c) (mem_cat.mpr (Or.inl
        (List.mem_map.mpr ⟨c,m,rfl⟩)))).resolve_left (by simp)
    | true =>
      refine Or.inr ⟨f,?_⟩
      intro c m
      exact (h (false,c) (mem_cat.mpr (Or.inr
        (List.mem_map.mpr ⟨c,m,rfl⟩)))).resolve_left (by simp)
  · rintro (⟨f,h⟩|⟨f,h⟩)
    · refine ⟨false,f,?_⟩
      intro t m
      rcases mem_cat.mp m with a|a
      · obtain ⟨c,mc,e⟩ := List.mem_map.mp a
        subst t; exact Or.inr (h c mc)
      · obtain ⟨c,_,e⟩ := List.mem_map.mp a
        subst t; exact Or.inl rfl
    · refine ⟨true,f,?_⟩
      intro t m
      rcases mem_cat.mp m with a|a
      · obtain ⟨c,_,e⟩ := List.mem_map.mp a
        subst t; exact Or.inl rfl
      · obtain ⟨c,mc,e⟩ := List.mem_map.mp a
        subst t; exact Or.inr (h c mc)

theorem disj_len (x y : Raw) : (disj x y).length=2*(x.length+y.length) := by
  simp only [disj,build,guardList,List.length_append,List.length_map]
  omega

theorem disj_three {x y : Raw} (a : Three x) (b : Three y) : Three (disj x y) := by
  have len : ∀ t, t ∈ guardList x y → t.2.length≤3 := by
    intro t m
    rcases mem_cat.mp m with m|m
    · obtain ⟨c,h,e⟩ := List.mem_map.mp m
      subst t; exact a _ h
    · obtain ⟨c,h,e⟩ := List.mem_map.mp m
      subst t; exact b _ h
  intro c m
  rcases mem_cat.mp m with z|z
  · obtain ⟨t,_,e⟩ := List.mem_map.mp z
    subst c
    unfold leftC
    cases t.2 <;> simp [head]
  · obtain ⟨t,h,e⟩ := List.mem_map.mp z
    subst c
    have t' := len t h
    unfold rightC
    cases e : t.2 <;> rw [e] at t' <;> simp [tail] at t' ⊢ <;> omega

#print axioms disj_sat
#print axioms disj_len
#print axioms disj_three
end LoopLock.Query
