-- 最大编号的非零行绝不能借用下一行。一次读到正一后，总费用不容许同时读到负二。
import LoopWideRead
namespace LoopLock.Normal
open Step
variable {n : Int} {vs : List Int} {es : List Slot} {cap : Nat} {w : Word}
    {r c : Int} {d : Bool}

theorem CleanOpt.off (t : CleanOpt n vs es cap w) (i : Int) : H i false ∉ w := by
  rw [←mem_left,t.noLeft]; simp

theorem CleanOpt.cleanRows (t : CleanOpt n vs es cap w) (i : Int) : clean n i 1 w :=
  fun j m => False.elim (t.off j m)

theorem CleanOpt.horiz (t : CleanOpt n vs es cap w) (leg : Legal n w) (m : H r d ∈ w) :
    r ∈ graphRows vs cap ∧ d=true := by
  cases d with
  | false => exact False.elim (t.off r m)
  | true =>
    have h := leg.row _ _ m
    have z := t.net r h.1 h.2
    rw [vx_occ h leg.row,no_left_single (t.off r),Int.sub_zero] at z
    by_cases r' : r ∈ graphRows vs cap
    · exact ⟨r',rfl⟩
    · rw [if_neg r'] at z
      have := occ_positive.mpr m
      omega

theorem CleanOpt.one (t : CleanOpt n vs es cap w) (sideOk : side vs cap≤n)
    (leg : Legal n w) (hr : r ∈ graphRows vs cap) : occ r true w=1 :=
  occurs_once (graph_layout (es:=es) sideOk) leg.row t.net hr (t.cleanRows r)

theorem CleanOpt.wider (t : CleanOpt n vs es cap w) (sideOk : side vs cap≤n)
    (leg : Legal n w) (hr : r ∈ graphRows vs cap)
    {a b : Word} (e : w=a++H r true::b) : quiet n r 2 a ∧ quiet n r 2 b := by
  subst w
  have lay := graph_layout (es:=es) sideOk
  have q := clear_side lay hr leg.row t.net (t.cleanRows r)
  have expand : ∀ y : Word, (∀ s, s ∈ y → s ∈ a++H r true::b) →
      quiet n r 1 y → quiet n r 2 y := by
    intro y sub u i d m z l k
    by_cases j : r=i
    · subst i
      intro _eq
      exact u r d m 0 (by decide) (by decide) (by simp)
    · have h := (t.horiz leg (sub _ m)).1
      exact lay.sep r i hr h j z l k
  exact ⟨expand _ (fun _ m => mem_cat.mpr (Or.inl m)) q.1,
    expand _ (fun _ m => mem_cat.mpr (Or.inr (List.mem_cons.mpr (Or.inr m)))) q.2⟩

theorem CleanOpt.read_or_later (t : CleanOpt n vs es cap w) (sideOk : side vs cap≤n)
    (hn : 2≤n) (leg : Legal n w) (sol : Reaches n (graphBoard n vs es cap) w)
    (hr : r ∈ graphRows vs cap) (hc : 0≤c ∧ c<n)
    {a b : Word} (e : w=a++H r true::b) :
    vy n c a=graphBits n vs es cap r c ∨
      (vy n c a= -2 ∧ r+3 ∈ graphRows vs cap ∧ graphBits n vs es cap (r+3) c=1) := by
  subst w
  have q := t.wider sideOk leg hr rfl
  have z := t.zero c
  have k := t.costs c hc.1 hc.2
  have y := interval (a:=[]) (b:=a) (e:=H r true::b) (t:=2) z (by rw [List.nil_append]; omega)
  have m := cannot_fix hn q.1 q.2 z (by omega)
  have s := (graph_reaches sideOk).mp sol
  have some : ∃ i, i ∈ graphRows vs cap ∧
      (r-vy n c a)%n=(i-graphBits n vs es cap i c)%n := by
    apply Classical.byContradiction
    intro no
    exact m (s.fixed _ _ (fun i h eq => no ⟨i,h,eq⟩))
  obtain ⟨i,hi,eq⟩ := some
  have bit := (graph_layout (es:=es) sideOk).bits i hi c
  rcases successor_only sideOk hr hi bit y.1 y.2 eq with ⟨e,u⟩|⟨e,x,u⟩
  · subst i; exact Or.inl u
  · subst i; exact Or.inr ⟨u,hi,x⟩

theorem CleanOpt.read (t : CleanOpt n vs es cap w) (sideOk : side vs cap≤n)
    (hn : 2≤n) (leg : Legal n w) (sol : Reaches n (graphBoard n vs es cap) w)
    (hr : r ∈ graphRows vs cap) (hc : 0≤c ∧ c<n)
    {a b : Word} (e : w=a++H r true::b) : vy n c a=graphBits n vs es cap r c := by
  rcases t.read_or_later sideOk hn leg sol hr hc e with ok|⟨lo,m,h⟩
  · exact ok
  · obtain ⟨i,hi,hit,top⟩ := last_hit (xs:=graphRows vs cap)
      (p:=fun j => graphBits n vs es cap j c=1) ⟨_,m,h⟩
    have t' := t.one sideOk leg hi
    obtain ⟨p,q,d⟩ := split_step (occ_positive.mp (show 0<occ i true w by omega))
    have u : vy n c p=1 := by
      rcases t.read_or_later sideOk hn leg sol hi hc d with o|⟨_,n,z⟩
      · exact o.trans hit
      · have := top _ n z; omega
    have z := two_apart (n:=n) (c:=c) (e.symm.trans d) (by rw [←e]; exact t.zero c)
      (by rw [←e]; exact t.costs _ hc.1 hc.2)
    omega

#print axioms CleanOpt.read
end LoopLock.Normal
