/-
SPDX-License-Identifier: MIT
误差严格小于两步不能放宽到两步。从行序目标向上两步造出一条长度二的短路。
中间盘是起点。即使估价一致且在所有非目标严格低估，允许误差二就能多展开一个区间外盘。
-/
import TinyRun
open OptimalSearch OptimalSearch.AStar OptimalSearch.AStar.Tie
namespace Geo.Near
set_option maxHeartbeats 1250000
variable {X : Type} {E : X → X → Prop} {s t x y : X} {next : X → List X}
  {H : X → Nat} {st : AStar.State X}

noncomputable def twoLess (E : X → X → Prop) (t x : X) := Relative.distance E t x-2

theorem under_two (E : X → X → Prop) (t : X) :
    Below E t (twoLess E t) 1 ∧
    ∀ x d, Exact E x t d → d≤twoLess E t x+2 := by
  have home : Exact E t t 0 := ⟨.root,fun _ _ => Nat.zero_le _⟩
  refine ⟨⟨by simp [twoLess,distance_value home],?_⟩,?_⟩
  · intro x d opt pos
    simp only [twoLess,distance_value opt,Nat.one_mul]
    omega
  intro x d opt
  simp only [twoLess,distance_value opt]
  omega

theorem under_consistent (rev : ∀ ⦃x y⦄, E x y → E y x) (t : X)
    (edge : E x y) : twoLess E t x≤twoLess E t y+1 := by
  have cmp := Relative.top_consistent rev t 1 0 edge
  simp only [Relative.top,Nat.sub_zero,Nat.one_mul] at cmp
  change Relative.distance E t x≤Relative.distance E t y+1 at cmp
  unfold twoLess
  omega

theorem next_min (iv : Inv E s t st) (start : (⟨s,0⟩ : Node X)∈st.history)
    (edge : E s y) (free : H y=0) (new : ∀ u∈st.history, u.x≠y) :
    ∃ v, Minimum H 1 st.queue v ∧ v.x=y := by
  have away (w : Node X) (hw : w∈st.queue) : 1≤w.g := by
    by_cases z : w.g=0
    · have p := iv.queueOk.1 w hw
      rw [z] at p
      have eq : s=w.x := by cases p;rfl
      exact False.elim (iv.queueOk.2.1 w hw ⟨_,start,eq,Nat.zero_le _⟩)
    omega
  rcases iv.children _ start y edge with ⟨v,hv,e,_⟩|⟨v,hv,e,h⟩
  · exact False.elim (new _ hv e)
  refine ⟨v,⟨hv,?_⟩,e⟩
  intro w hw
  have := away w hw
  change v.g≤0+1 at h
  simp only [AStar.score,Nat.one_mul,e,free]
  omega

variable [DecidableEq X]

theorem at_zero (w : Walk E s 0 t) : s=t := by cases w;rfl

theorem fork (enum : Enumerates E next) (go : E s t) (detour : E s y)
    (far : Exact E y t 2)
    (ne : s≠y) (stOff : s≠t) (off : y≠t) :
    (∃ st u, PrefixRun next (twoLess E t) 1 s t 1 st ∧
      Minimum (twoLess E t) 1 st.queue u ∧ u.x=t) ∧
    (∃ st u, PrefixRun next (twoLess E t) 1 s t 2 st ∧
      Minimum (twoLess E t) 1 st.queue u ∧ u.x=t ∧ y∈st.history.map Node.x) ∧
    ¬Between E s t 1 y := by
  let a : Node X := ⟨s,0⟩
  have least : Minimum (twoLess E t) 1 (init s).queue a := by
    refine ⟨by simp [init,a],?_⟩
    intro w hw
    have : w=a := (List.mem_cons.mp hw).resolve_right (by intro h;cases h)
    rw [this]
    exact Nat.le_refl _
  have run : PrefixRun next (twoLess E t) 1 s t 1 (expand next (init s) a) :=
    .step .initRun least stOff
  have iv := run_inv enum run
  have start : a∈(expand next (init s) a).history := List.mem_cons_self _ _
  have h := (under_two E t).1.1
  obtain ⟨w,g,e⟩ := next_min iv start go h iv.noGoal
  have free : twoLess E t y=0 := by simp [twoLess,distance_value far]
  have never : ∀ u∈(expand next (init s) a).history, u.x≠y := by
    intro u hu
    have e : u=a := (List.mem_cons.mp hu).resolve_right (by intro h;cases h)
    exact e.symm ▸ ne
  obtain ⟨v,best,same⟩ := next_min iv start detour free never
  have r := PrefixRun.step run best (fun eq => off (same.symm.trans eq))
  have j := run_inv enum r
  obtain ⟨z,b,c⟩ := next_min j (List.mem_cons_of_mem _ start) go h j.noGoal
  refine ⟨⟨_,_,run,g,e⟩,⟨_,_,r,b,c,List.mem_map.mpr ⟨v,List.mem_cons_self _ _,same⟩⟩,?_⟩
  rintro ⟨i,k,_,q,d⟩
  have := far.2 _ q
  omega

end Geo.Near


open ClearRows Parking Belt.Reversed OptimalSearch.Sliding.Hard
namespace Geo.Basin.Tiny
open Near
variable {n : Nat}

def north2 (n : Nat) := Belt.next (near1 n) (upAt (near1 n).2)

theorem sharp_cut (big : 3≤n) :
    Exact (RealEdge n) (near1 n) (rowGoal n) 1 ∧
    Exact (RealEdge n) (north2 n) (rowGoal n) 2 ∧
    Geo.Below (RealEdge n) (rowGoal n) (twoLess (RealEdge n) (rowGoal n)) 1 ∧
    (∀ x d, Exact (RealEdge n) x (rowGoal n) d →
      d≤twoLess (RealEdge n) (rowGoal n) x+2) ∧
    (∀ x y, RealEdge n x y → twoLess (RealEdge n) (rowGoal n) x≤
      twoLess (RealEdge n) (rowGoal n) y+1) ∧
    (∃ st u, PrefixRun (adjacent n) (twoLess (RealEdge n) (rowGoal n)) 1
        (near1 n) (rowGoal n) 1 st ∧
      Minimum (twoLess (RealEdge n) (rowGoal n)) 1 st.queue u ∧ u.x=rowGoal n) ∧
    (∃ st u, PrefixRun (adjacent n) (twoLess (RealEdge n) (rowGoal n)) 1
        (near1 n) (rowGoal n) 2 st ∧
      Minimum (twoLess (RealEdge n) (rowGoal n)) 1 st.queue u ∧ u.x=rowGoal n ∧
        north2 n∈st.history.map Node.x) ∧
    ¬Between (RealEdge n) (near1 n) (rowGoal n) 1 (north2 n) := by
  have ok := goal_full (show 0<n by omega)
  have solid : Belt.Solid n (rowGoal n) := ok
  have up := solid.take (show InBoard n (upAt (rowGoal n).2) by
    simp [InBoard,upAt,rowGoal];omega) (.inr ⟨rfl,.inr (by simp [upAt])⟩)
  have f : RealEdge n (rowGoal n) (near1 n) := up.1
  have solid1 : Belt.Solid n (near1 n) := walk_full ok (.snoc .root f)
  have twice := solid1.take (show InBoard n (upAt (near1 n).2) by
    simp [InBoard,near1,Belt.next,upAt,rowGoal];omega) (.inr ⟨rfl,.inr (by simp [upAt])⟩)
  have g : RealEdge n (near1 n) (north2 n) := twice.1
  have diff : near1 n≠north2 n := by
    intro e
    have eq := congrArg (fun v => v.2.1) e
    simp [north2,Belt.next,upAt] at eq
    omega
  have d1 : near1 n≠rowGoal n := by
    intro e
    have eq := congrArg (fun v => v.2.1) e
    simp [near1,Belt.next,upAt] at eq
    omega
  have d2 : north2 n≠rowGoal n := by
    intro e
    have eq := congrArg (fun v => v.2.1) e
    simp [north2,near1,Belt.next,upAt] at eq
    omega
  have step : Walk (RealEdge n) (near1 n) 1 (rowGoal n) := .snoc .root (edge_rev f)
  have close : Exact (RealEdge n) (near1 n) (rowGoal n) 1 := by
    refine ⟨step,?_⟩
    intro k h
    by_cases z : k=0
    · subst k
      have same : near1 n=rowGoal n := at_zero h
      contradiction
    omega
  have reach := Walk.cons (edge_rev g) step
  have far : Exact (RealEdge n) (north2 n) (rowGoal n) 2 := by
    refine ⟨reach,?_⟩
    intro k h
    by_cases z : k=0
    · subst k
      have same : north2 n=rowGoal n := at_zero h
      contradiction
    have := path_color reach
    have := path_color h
    omega
  have ht := under_two (RealEdge n) (rowGoal n)
  exact ⟨close,far,ht.1,ht.2,
    fun _ _ e => under_consistent (fun _ _ e => edge_rev e) _ e,
    Near.fork (standard_edges n) (edge_rev f) g far diff d1 d2⟩

#print axioms sharp_cut
end Geo.Basin.Tiny

