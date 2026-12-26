-- 在相差一条合法单位步的两个可达盘上，距离差恰为正负一。结论不需要边长偶性。
import LoopPrivateFirst
namespace LoopLock.Compare
open LoopLock.Sharp Step

def after (n : Int) (P : Board) (s : Step) : Board := fun p => canon n (act n s (P p))

variable {n : Int} {P : Board} {s : Step} {v : Word}

theorem after_solve : Solves n (after n P s) v ↔ Solves n P (s::v) := by
  unfold Solves after
  simp only [run_canon,run]

theorem after_perm (h : BoardPerm n P) (r : Reachable n P) (hn : 0<n) :
    BoardPerm n (after n P s) := by
  obtain ⟨_,w,_,sol,_⟩ := r
  apply Reaches.perm (w:=undo w++[s]) _ hn
  intro p hp
  rw [run_append,←run_canon,(sol.reach h) _ hp]
  rfl

theorem after_cancel (h : Solves n P v) : Solves n (after n P s) (reverseStep s::v) := by
  rw [after_solve]
  intro p hp
  rw [run,run,step_inverse]
  exact h p hp

theorem legal_cons (l : Legal n [s]) (r : Legal n v) : Legal n (s::v) := l.append r

theorem leg_inverse (l : Legal n [s]) : Legal n [reverseStep s] := l.undo_legal

theorem after_reachable (r : Reachable n P) (l : Legal n [s]) :
    Reachable n (after n P s) := by
  obtain ⟨_,w,h,sol,_⟩ := r
  exact ⟨_,_,legal_cons (leg_inverse l) h,after_cancel sol,rfl⟩

theorem realize_d (r : Reachable n P) : ∃ w, Optimal n P w ∧ w.length=distance n P r := by
  have e := least_spec (p:=Feasible n P) r
  obtain ⟨w,leg,sol,len⟩ := e.1
  exact ⟨w,⟨leg,sol,fun v l s => len.symm ▸ e.2 _ ⟨v,l,s,rfl⟩⟩,len⟩

theorem d_jump (r : Reachable n P) (l : Legal n [s]) :
    distance n (after n P s) (after_reachable r l)≤distance n P r+1 := by
  obtain ⟨a,x,h⟩ := realize_d r
  obtain ⟨b,y,k⟩ := realize_d (after_reachable r l)
  have t := y.2.2 _ (legal_cons (leg_inverse l) x.1) (after_cancel x.2.1)
  rw [List.length_cons] at t
  omega

theorem drop_iff (r : Reachable n P) (l : Legal n [s]) :
    distance n (after n P s) (after_reachable r l)+1=distance n P r ↔ starts n P s := by
  obtain ⟨a,x,h⟩ := realize_d r
  obtain ⟨b,y,k⟩ := realize_d (after_reachable r l)
  have t := legal_cons l y.1
  have u := after_solve.mp y.2.1
  have lo := x.2.2 _ t u
  rw [List.length_cons] at lo
  constructor
  · intro eq
    refine ⟨b,t,u,?_⟩
    intro w wl ws
    have z := x.2.2 w wl ws
    rw [List.length_cons]
    omega
  · rintro ⟨v,opt⟩
    have leg : Legal n v := (legal_parts (u:=[s]) (v:=v) opt.1).2
    have z := y.2.2 _ leg (after_solve.mpr opt.2.1)
    have z' := opt.2.2 a x.1 x.2.1
    rw [List.length_cons] at z'
    omega

theorem down_legal {c : Int} (good : 0≤c ∧ c<n) : Legal n [V c true] := by
  refine ⟨by simp [validRows],?_⟩
  intro i b m
  simp at m
  rw [m.1]; exact good

theorem exact_jump {n u : Int} {vs : List Int} {es : List Slot} {cap : Nat}
    (g : Graph vs es cap) (h : side vs cap+1<n) (m : 2≤vs.length)
    (a : (u,u) ∈ slots vs es cap)
    (r : Reachable n (graphBoard n vs es cap))
    (l : Legal n [V (privateCol (slots vs es cap) u) true]) :
    let P := graphBoard n vs es cap
    let s := V (privateCol (slots vs es cap) u) true
    let d := distance n P r
    let k := distance n (after n P s) (after_reachable r l)
    (GoodFirst vs es u → k+1=d) ∧ (¬GoodFirst vs es u → k=d+1) := by
  dsimp only
  rw [← private_first g h m a]
  refine ⟨(drop_iff r l).mpr,?_⟩
  intro no
  have le : side vs cap≤n := by omega
  obtain ⟨v,opt,sz⟩ := realize_d (after_reachable r l)
  have t := legal_cons l opt.1
  have e := after_solve.mp opt.2.1
  have len := graph_distance g le
  rw [←charge_factor] at len
  have up := d_jump r l
  have lo : charge vs.length cap (pc vs es)+2≤
      ((V (privateCol (slots vs es cap) u) true::v).length : Int) := by
    by_cases few : ((V (privateCol (slots vs es cap) u) true::v).length : Int)<
        charge vs.length cap (pc vs es)+2
    · exact False.elim (no (private_exists g le a (leading_private g h m a t e few)))
    · omega
  rw [List.length_cons] at lo
  omega

#print axioms drop_iff
#print axioms exact_jump
end LoopLock.Compare
