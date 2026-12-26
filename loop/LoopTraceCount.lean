-- 给定横步行序后，各段的竖步互相独立。解析实际动作字时第一段长度由两端唯一确定。
import LoopColumns
namespace LoopLock.Counting
open LoopLock.Normal LoopLock.Sharp Step

def Trace (n : Int) (rows : List Int) (x : Int → Int → Int) (y : Int → Int)
    (rs : List Int) (w : Word) : Prop := Legal n w ∧ Canonical n rows x y w ∧ scan rows w=rs

def ways (n : Int) (x : Int → Int → Int) (y : Int → Int) : List Int → Nat
  | [] => fact (delta n y zeroVec).toNat
  | r::rs => fact (delta n y (x r)).toNat * ways n x (x r) rs

variable {n : Int} {x : Int → Int → Int} {rows rs : List Int} {r : Int}
  {y : Int → Int} {w : Word}

theorem trace_nil : Trace n rows x y [] w ↔ Gap n y zeroVec w := by
  constructor
  · rintro ⟨l,a,e⟩
    cases a with
    | finish t => exact ⟨l,t⟩
    | follow m t _ => rw [scan_join,no_read t.1,List.nil_append,scan,if_pos m] at e; contradiction
  · rintro ⟨l,t⟩
    exact ⟨l,.finish t,no_read t.1 _⟩

theorem trace_cons (hr : r ∈ rows) (b : 0≤r ∧ r<n) :
    Trace n rows x y (r::rs) w ↔
    ∃ v, Gap n y (x r) v ∧ ∃ u, Trace n rows x (x r) rs u ∧ w=v++H r true::u := by
  constructor
  · rintro ⟨l,a,e⟩
    cases a with
    | finish t => rw [no_read t.1] at e; contradiction
    | @follow v _ i u m t z =>
      rw [scan_join,no_read t.1,List.nil_append,scan,if_pos m,List.cons.injEq] at e
      obtain ⟨rfl,d⟩ := e
      obtain ⟨lv,lu⟩ := legal_parts l
      have f : Legal n u := (legal_parts (u:=[H i true]) (v:=u) lu).2
      exact ⟨v,⟨lv,t⟩,u,⟨f,z,d⟩,rfl⟩
  · rintro ⟨v,⟨lv,t⟩,u,⟨lu,z,d⟩,rfl⟩
    have l : Legal n [H r true] := by
      refine ⟨?_,by simp⟩
      intro i a m
      simp at m
      exact m.1.symm ▸ b
    refine ⟨lv.append (l.append lu),.follow hr t z,?_⟩
    rw [scan_join,no_read t.1,List.nil_append,scan,if_pos hr,d]

theorem trace_count (hn : 0<n) (bx : ∀ r, r ∈ rows → binary (x r))
    (by' : binary y) (bound : ∀ r, r ∈ rows → 0≤r ∧ r<n)
    (sub : ∀ r, r ∈ rs → r ∈ rows) :
    Counts (Trace n rows x y rs) (ways n x y rs) := by
  induction rs generalizing y with
  | nil => exact (gap_count hn by' binary_zero).replace (fun _ => trace_nil.symm)
  | cons r rs ih =>
    have m := sub r (List.mem_cons_self _ _)
    have br := bx _ m
    have t := ih br (fun i a => sub i (List.mem_cons.mpr (Or.inr a)))
    have z := gap_count hn by' br
    apply (z.combine (f:=fun v u => v++H r true::u) t ?_).replace
    · exact fun _ => (trace_cons m (bound _ m)).symm
    · intro v v' u u' l l' _ _ e
      have h := List.append_inj e ((l.length hn by' br).trans (l'.length hn by' br).symm)
      exact ⟨h.1,(List.cons.inj h.2).2⟩

theorem delta_self (n : Int) (y : Int → Int) : delta n y y=0 := by
  unfold delta
  simp [norm,total_zero]

theorem ways_map (n : Int) (x : Int → Int → Int) (own : Int → Int) (y : Int → Int)
    (rs : List Int) : ways n x y (rs.map own)=ways n (fun r => x (own r)) y rs := by
  induction rs generalizing y with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,ways,ih,ways]

theorem ways_squash (n : Int) (x : Int → Int → Int) (y : Int → Int) (vs : List Int) :
    ways n x y (squash vs)=ways n x y vs := by
  induction vs generalizing y with
  | nil => rfl
  | cons i vs ih =>
    rw [squash,ways,←ih (x i)]
    cases squash vs with
    | nil => rfl
    | cons j js =>
      rw [prepend]
      by_cases e : i=j
      · subst j; simp [ways,delta_self,fact]
      · simp [e,ways]

#print axioms trace_count
#print axioms ways_squash
end LoopLock.Counting
