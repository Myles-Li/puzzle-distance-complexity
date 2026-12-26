-- 若给定列首读或尾读为零，额外保留同列首步或尾步至少多付两步。
import LoopSharp
namespace LoopLock.Sharp
open Step

theorem scan_join (chosen : List Int) (u v : Word) :
    scan chosen (u++v) = scan chosen u ++ scan chosen v := by
  induction u with
  | nil => rfl
  | cons s u ih =>
    cases s with
    | V j d => exact ih
    | H i d =>
      cases d with
      | false => exact ih
      | true => by_cases h : i ∈ chosen <;> simp [scan,h,ih]

theorem step_norm (d : Bool) : norm (unit d)=1 ∧ norm (-unit d)=1 := by
  cases d <;> decide

theorem first_cost {n c r : Int} {d : Bool} {w : Word} {x : Int → Int}
    {chosen rs : List Int}
    (rd : Reads n c x chosen 0 (V c d::w))
    (net : vy n c (V c d::w) = 0)
    (first : scan chosen (V c d::w)=r::rs) (z : x r=0) :
    trip x 0 (r::rs)+2 ≤ cost n c (V c d::w) := by
  have rem : Reads n c x chosen (unit d) w := by
    intro a j b e h
    have a' := rd (V c d::a) j b (by rw [e]; rfl) h
    simpa [vy,dy] using a'
  have zero : unit d + vy n c w = 0 := by simpa [vy,dy] using net
  have t := trip_cheap rem zero
  change scan chosen w=r::rs at first
  rw [first,trip,z,Int.sub_zero,(step_norm d).1] at t
  rw [trip,z]
  simp only [cost,hit,if_true]
  have u : norm (0-0)=0 := by decide
  rw [u]; omega

theorem shifted_trip {x : Int → Int} {r : Int} (z : x r=0) (rs : List Int)
    (a b : Int) :
    trip (fun i => x i-b) (a-b) (rs++[r]) = trip x a (rs++[r])+norm (-b) := by
  induction rs generalizing a with
  | nil =>
    simp only [List.nil_append,trip,z]
    rw [show a-b-(0-b)=a-0 by omega,show 0-b = -b by omega,show norm 0 = 0 by decide]
    omega
  | cons i rs ih =>
    rw [List.cons_append,trip,trip,ih]
    rw [show a-b-(x i-b)=a-x i by omega]; omega

theorem last_cost {n c r : Int} {d : Bool} {w : Word} {x : Int → Int}
    {chosen rs : List Int}
    (rd : Reads n c x chosen 0 (w++[V c d]))
    (net : vy n c (w++[V c d]) = 0)
    (last : scan chosen (w++[V c d])=rs++[r]) (z : x r=0) :
    trip x 0 (rs++[r])+2 ≤ cost n c (w++[V c d]) := by
  have rem : Reads n c (fun i => x i-(-unit d)) chosen (0-(-unit d)) w := by
    intro a j b e h
    have v := rd a j (b++[V c d]) (by rw [e,List.append_assoc]; rfl) h
    dsimp only; omega
  have zero : 0-(-unit d) + vy n c w = 0 := by
    simp [vy_append,vy,dy] at net
    omega
  have t := trip_cheap rem zero
  rw [scan_join,show scan chosen [V c d]=[] by rfl,List.append_nil] at last
  rw [last,shifted_trip z,Int.neg_neg,(step_norm d).1] at t
  simp only [cost_append,cost,hit,if_true]
  omega

#print axioms first_cost
#print axioms last_cost
end LoopLock.Sharp
