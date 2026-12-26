-- SPDX-License-Identifier: MIT
-- 单牌表数量下界。坐标是从一开始的（行，列），位移方向按数字牌而非空格计。
import PayerClaims
open ClearRows Parking OptimalSearch OptimalSearch.Sliding OptimalSearch.Sliding.Hard Belt.Reversed
namespace Geo.Roster
open Wind Drift
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k r m L : Nat} {a b c t p q : XY} {x y : Normal n}

-- 每一个命令同时跟踪全体数字牌，验证二十步闭路的净作用。
def Effect (n : Nat) (a b : XY) (f : XY → XY) :=
  ∀ x : Normal n, Filled n x → x.2=a →
    ∃ y : Normal n, Filled n y ∧ y.2=b ∧ (∀ i,y.1 i=f (x.1 i)) ∧
      ∃ d, Walk (RealEdge n) x d y

def swapAt (a b v : XY) := if v=a then b else if v=b then a else v

theorem hop (hb : InBoard n b) (edge : Adj a b) : Effect n a b (swapAt a b) := by
  intro x ok eq
  have diff : b≠x.2 := by rw [eq]; unfold Adj at edge; intro h;subst b;omega
  let y : Normal n := (scatter x.1 x.2 b,b)
  have e : RealEdge n x y := ⟨ok.1,hb,by rw [eq];exact edge,rfl,ok.2 _ hb diff⟩
  refine ⟨y,advance ok e,rfl,?_,1,.snoc .root e⟩
  intro i
  have away : x.1 i≠a := by rw [←eq];exact ok.1.apart i
  simp [y,scatter,swapAt,eq,away]

theorem idle (a : XY) : Effect n a a id :=
  fun x ok eq => ⟨x,ok,eq,fun _ => rfl,0,.root⟩

theorem Effect.after {f g : XY → XY} (first : Effect n a b f) (last : Effect n b c g) :
    Effect n a c (fun z => g (f z)) := by
  intro x good eq
  obtain ⟨y,ok,blank,act,d,p⟩ := first x good eq
  obtain ⟨z,endok,fin,go,e,q⟩ := last y ok blank
  exact ⟨z,endok,fin,fun i => by rw [go,act],d+e,p.join q⟩

def tour (a : XY) : List XY → XY → XY
  | [] => id
  | b::l => fun z => tour b l (swapAt a b z)

def linked (n : Nat) (b a : XY) : List XY → Prop
  | [] => a=b
  | c::l => InBoard n c ∧ Adj a c ∧ linked n b c l

theorem tour_effect {l : List XY} (path : linked n b a l) :
    Effect n a b (tour a l) := by
  induction l generalizing a with
  | nil => change a=b at path;subst b;exact idle a
  | cons c l ih => rw [linked] at path;exact (hop path.1 path.2.1).after (ih path.2.2)

-- 三行两列，空格在右下。UULDRDLUURDLDRUULDRD 同时交换上两行的左右邻牌。
def word (r j : Int) : List XY :=
  let z := (r+2,j+1)
  let d := (r+1,j+1)
  let b := (r,j+1)
  let a := (r,j)
  let c := (r+1,j)
  let e := (r+2,j)
  [d,b,a,c,d,z,e,c,a,b,d,c,e,z,d,b,a,c,d,z]

def pair (r j : Int) (x : XY) : XY :=
  if r≤x.1 ∧ x.1≤r+1 then
    if x.2=j then (x.1,j+1) else if x.2=j+1 then (x.1,j) else x
  else x

theorem avoids {v : XY} {l : List XY} (off : v≠a) (mem : v∉l) : tour a l v=v := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    have ne : v≠b := fun e => mem (by simp [e])
    change tour b l (swapAt a b v)=v
    simp only [swapAt,if_neg off,if_neg ne]
    exact ih ne (fun m => mem (List.mem_cons_of_mem _ m))

theorem double_swap (r j : Int) : tour (r+2,j+1) (word r j)=pair r j := by
  funext v
  have a : r≠r+1 := by omega
  have b : r≠r+2 := by omega
  have c : r+1≠r+2 := by omega
  have d : j≠j+1 := by omega
  have e : r≤r+1 := by omega
  have f : r≤r+2 := by omega
  have g : ¬ r+2≤r+1 := by omega
  by_cases h : v∈[(r,j),(r,j+1),(r+1,j),(r+1,j+1),(r+2,j),(r+2,j+1)]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h <;> subst v <;>
      simp [tour,swapAt,word,pair,Prod.mk.injEq,id_eq,a,b,c,d,e,f,g,
        Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Int.le_refl,and_self,and_false,false_and,
        ite_true,ite_false]
  have off : v≠(r+2,j+1) := fun e => h (by simp [e])
  have miss : v∉word r j := by
    simp only [word,List.mem_cons,List.not_mem_nil] at *
    intro eq
    rcases eq with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1
    all_goals first | contradiction | subst v; simp at h
  rw [avoids off miss]
  obtain ⟨x,y⟩ := v
  simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at h
  unfold pair
  repeat' split
  all_goals simp only [Prod.mk.injEq] <;> omega

theorem patch {r j : Int} (fit : 1≤r ∧ r+2≤n ∧ 1≤j ∧ j+1≤n) :
    Effect n (r+2,j+1) (r+2,j+1) (pair r j) := by
  have a : 1≤r+1 := by omega
  have b : 1≤r+2 := by omega
  have c : r+1≤n := by omega
  have d : r≤n := by omega
  have e : 1≤j+1 := by omega
  have f : j≤n := by omega
  have g : r+1+1=r+2 := by omega
  rw [←double_swap]
  apply tour_effect
  simp [word,linked,InBoard,Adj,fit.1,fit.2.1,fit.2.2.1,fit.2.2.2,a,b,c,d,e,f,g]

#print axioms double_swap
#print axioms patch
end Geo.Roster
