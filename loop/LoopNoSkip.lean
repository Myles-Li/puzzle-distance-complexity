-- 在有私有列的实例中，最短字不能靠重复横步漏掉整组顶点。
import LoopTranslation
namespace LoopLock.Normal
open Step

variable {n r c : Int} {rows cols bad : List Int} {x : Int → Int → Int} {w : Word}

def Net (n : Int) (rows : List Int) (w : Word) :=
  ∀ i, 0≤i → i<n → vx n i w=if i ∈ rows then 1 else 0

theorem no_left_single {r : Int} {w : Word} (off : H r false ∉ w) : occ r false w=0 := by
  have := occ_nonneg r false w
  have := mt occ_positive.mp off
  omega

theorem unique_side {r : Int} {a b : Word} (can : 0≤r ∧ r<n)
    (valid : validRows n (a++H r true::b))
    (off : H r false ∉ a++H r true::b)
    (one : occ r true (a++H r true::b)=1) :
    quiet n r 0 a ∧ quiet n r 0 b := by
  have z := occ_nonneg r true a
  have y := occ_nonneg r true b
  rw [occ_append,occ,if_pos ⟨rfl,rfl⟩] at one
  have notIn : ∀ i d, H i d ∈ a ∨ H i d ∈ b → ∀ j : Int,
      -0≤j → j≤0 → (r+j)%n≠i%n := by
    intro i d m j l u eq
    have mem : H i d ∈ a++H r true::b := mem_cat.mpr
      (m.imp_right (fun t => List.mem_cons.mpr (Or.inr t)))
    rw [show j=0 by omega,Int.add_zero] at eq
    have e := canonical_eq can (valid i d mem) eq
    subst i
    cases d with
    | false => exact off mem
    | true =>
      rcases m with h|h <;> have := occ_positive.mpr h <;> omega
  exact ⟨fun i d m => notIn i d (Or.inl m),fun i d m => notIn i d (Or.inr m)⟩

theorem left_at_center (hn : 2<n) (lay : Layout n 1 rows cols x)
    (valid : validRows n w) (sol : Realizes n rows x w) (net : Net n rows w)
    (hz : vy n c w=0) (small : cost n c w≤1) (hr : r ∈ rows) (bit : x r c=1) :
    r ∈ leftRows w := by
  apply mem_left.mpr
  apply Classical.byContradiction
  intro off
  have h := lay.canonical _ hr
  have one := net r h.1 h.2
  rw [vx_occ h valid,no_left_single off,Int.sub_zero,if_pos hr] at one
  obtain ⟨a,b,e⟩ := split_step (occ_positive.mp (show 0<occ r true w by omega))
  subst w
  have sides := unique_side h valid off one
  have z : vy n c a=1 := by
    apply lock_one (t:=0) (by omega) sides.1 sides.2 hz small
    intro e l u _ne
    exact near_fixed (by omega) lay sol hr c e (by omega) (by omega) (by omega)
  have t := interval (a:=[]) (b:=a) (e:=H r true::b) (t:=0) hz small
  omega

theorem left_at_above (hn : 2<n) (lay : Layout n 1 rows cols x)
    (valid : validRows n w) (sol : Realizes n rows x w) (net : Net n rows w)
    (hz : vy n c w=0) (small : cost n c w≤1) (hr : r ∈ rows) (bit : x r c=1) :
    ∃ i, i ∈ leftRows w ∧ i≠r ∧ (r+(-1))%n=i%n := by
  have non : ¬quiet n (r-1) 0 w := by
    intro q
    have t : run n (r-1,c) w=(r-1+vy n c w,c) := by
      apply vertical_only q
      intro a b e
      subst w
      have := interval (a:=[]) (b:=a) (e:=b) (t:=0) hz small
      omega
    have z := (sol.ring r hr c).2
    rw [bit,t] at z
    have k := mod_small (show c%n=(c+1)%n from z) (by omega) (by omega)
    omega
  apply Classical.byContradiction
  intro deny
  apply non
  intro i d m e lo hi eq
  rw [show e=0 by omega,Int.add_zero,show r-1=r+(-1) by omega] at eq
  have ne : i≠r := by
    intro z; subst i
    have := mod_small eq (by omega) (by omega)
    omega
  have outside : i ∉ rows := fun hi => lay.sep r i hr hi (Ne.symm ne) (-1)
    (by decide) (by decide) eq
  apply deny
  refine ⟨i,mem_left.mpr ?_,ne,eq⟩
  cases d with
  | false => exact m
  | true =>
    have u := valid _ _ m
    have z := net _ u.1 u.2
    rw [vx_occ u valid,if_neg outside] at z
    have := occ_positive.mpr m
    exact occ_positive.mp (by omega)

#print axioms left_at_center
#print axioms left_at_above
end LoopLock.Normal

namespace LoopLock.Normal
open Step
variable {n r c : Int} {rows cols bad : List Int} {x : Int → Int → Int} {w : Word}

theorem strict_dirty (lay : Layout n 1 rows cols x) (diff : distinct bad)
    (sub : ∀ i, i ∈ bad → i ∈ rows) (dirty : ∀ i, i ∈ bad → ¬clean n i 1 w)
    (hr : r ∈ rows) (h : r ∈ leftRows w)
    (above : ∃ i, i ∈ leftRows w ∧ i≠r ∧ (r+(-1))%n=i%n) :
    bad.length < (leftRows w).length := by
  obtain ⟨a,b,e⟩ := extract_mem h
  have z := above
  rw [e] at z
  obtain ⟨i,m,ne,eq⟩ := z
  have t := without_mem ne m
  let R := fun r i : Int => ∃ d : Int, -1≤d ∧ d≤1 ∧ (r+d)%n=i%n
  have sep : ∀ s u, s ∈ rows → u ∈ rows → ∀ j, R s j → R u j → s=u := by
    intro s u hs hu j h1 h2
    obtain ⟨d,l,k,q⟩ := h1
    obtain ⟨f,a,b,v⟩ := h2
    have z := add_congr (q.trans v.symm) (-f)
    rw [show s+d + -f = s+(d-f) by omega,show u+f + -f = u by omega] at z
    apply Classical.byContradiction
    intro sn
    exact lay.sep _ _ hs hu sn _ (by omega) (by omega) z
  have le : bad.length≤(a++b).length := by
    apply packing (R:=R) diff
    · intro s hs
      apply Classical.byContradiction
      intro contra
      apply dirty _ hs
      intro j hj d l k u
      have old := mem_left.mpr hj
      rw [e] at old
      by_cases id : j=r
      · subst j
        have v := sep s r (sub _ hs) hr r ⟨d,l,k,u⟩ ⟨0,by decide,by decide,by simp⟩
        subst s
        exact contra ⟨i,t,(-1),by decide,by decide,eq⟩
      · exact contra ⟨j,without_mem id old,d,l,k,u⟩
    · exact fun s u hs hu => sep s u (sub _ hs) (sub _ hu)
  rw [List.length_append] at le
  rw [e,List.length_append,List.length_cons]
  omega

theorem all_active (hn : 2<n) (lay : Layout n 1 rows cols x)
    (valid : validRows n w) (sol : Realizes n rows x w) (net : Net n rows w)
    (hz : vy n c w=0) (hr : r ∈ rows) (bit : x r c=1)
    (diff : distinct bad) (sub : ∀ i, i ∈ bad → i ∈ rows)
    (dirty : ∀ i, i ∈ bad → ¬clean n i 1 w) (tight : bad.length=(leftRows w).length) :
    2≤cost n c w := by
  by_cases small : cost n c w≤1
  · have l := left_at_center hn lay valid sol net hz small hr bit
    have j := left_at_above hn lay valid sol net hz small hr bit
    have := strict_dirty lay diff sub dirty hr l j
    omega
  · omega

#print axioms all_active
end LoopLock.Normal
