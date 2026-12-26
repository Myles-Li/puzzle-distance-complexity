-- 近似传递只用自然数乘法，显式给出截断规模和剩余间隔。
import LoopTours
namespace LoopLock.Tours

-- 这里 c 为解码后回路代价，τ 为最优回路代价。
theorem transfer_ineq {m c τ w d a b : Nat}
    (mt : m ≤ τ) (cw : 2*c + 5*m ≤ w) (dt : d ≤ 5*m + 2*τ + 2)
    (ratio : b*w ≤ (a+b)*d) :
    2*(b*c) ≤ 2*(b*τ)+7*(a*τ)+2*(a+b) := by
  rw [Nat.add_mul] at ratio
  have lo := Nat.mul_le_mul_left b cw
  have hi := Nat.mul_le_mul_left (a+b) dt
  have am := Nat.mul_le_mul_left a mt
  simp only [Nat.mul_add,Nat.mul_left_comm b 2,Nat.mul_left_comm b 5] at lo
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_left_comm b 2,Nat.mul_left_comm b 5,
    Nat.mul_left_comm a 2,Nat.mul_left_comm a 5,Nat.mul_comm a 2,Nat.mul_comm b 2] at hi
  omega

-- R 为上游困难因子 1+1/R 的分母。下游误差为 a/b 时，
-- m ≥ 4R(a+b) 足以得到严格优于 1+1/R 的统一有理数因子。
def den (R b : Nat) := 4 * (R*b)
def num (R a b : Nat) := den R b + 14*(R*a)+1

theorem transfer_large {R c τ a b : Nat}
    (large : 4*(R*(a+b)) ≤ τ)
    (bound : 2*(b*c) ≤ 2*(b*τ)+7*(a*τ)+2*(a+b)) :
    den R b * c ≤ num R a b * τ := by
  have k := Nat.mul_le_mul_left R bound
  simp only [Nat.mul_add,Nat.mul_left_comm R 2,Nat.mul_left_comm R 7] at k large
  simp only [num,den,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]
  omega

theorem transfer_strict {R a b : Nat} (pos : 0 < R) (small : 7*(R*a) < 2*b) :
    0 < den R b ∧ R * num R a b < (R+1) * den R b := by
  have h : 14*(R*a)+1 < 4*b := by omega
  have g := Nat.mul_lt_mul_of_pos_left h pos
  rw [Nat.mul_left_comm R 4] at g
  have bp : b>0 := by
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ small)
    | succ _ => exact Nat.succ_pos _
  have p := Nat.mul_pos pos bp
  unfold num den
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_add]
  rw [Nat.mul_add] at g
  omega

theorem close_decoded {vs : List Int} {es : List Slot} {n : Int} {w : Word}
    (g : Graph vs es 3) (board : side vs 3 ≤ n) (legal : Legal n w)
    (sol : Solves n (graphBoard n vs es 3) w) :
    let pi := graphReadSolution n vs 3 w
    Order vs pi ∧ 2*cost es pi + 5*vs.length ≤ w.length := by
  have h := graphReadSolution_spec g board legal sol
  obtain ⟨o,q⟩ := h
  refine ⟨o,?_⟩
  dsimp only
  rw [cost,o.len g.points]
  rw [charge_factor] at q
  have t := close_le es (graphReadSolution n vs 3 w)
  omega

theorem upper_distance {vs : List Int} {es : List Slot} {n : Int}
    (g : Graph vs es 3) (board : side vs 3 ≤ n) (m : 3 ≤ vs.length) :
    distance n (graphBoard n vs es 3) (graph_reachable g board) ≤
      5*vs.length + 2*opt vs es + 2 := by
  have e := graph_distance g board
  have t := path_cover_identity (es:=es) g.points (by omega)
  have p := opt_size g.points es
  omega

-- 结论同时给出合法点序、可计算的解码函数及严格统一的间隔。
theorem transfer {vs : List Int} {es : List Slot} {n : Int} {w : Word} {R a b : Nat}
    (g : Graph vs es 3) (board : side vs 3 ≤ n) (m : 3 ≤ vs.length)
    (pos : 0 < R) (small : 7*(R*a) < 2*b) (large : 4*(R*(a+b)) ≤ vs.length)
    (legal : Legal n w) (sol : Solves n (graphBoard n vs es 3) w)
    (ratio : b*w.length ≤ (a+b)*distance n (graphBoard n vs es 3) (graph_reachable g board)) :
    let pi := graphReadSolution n vs 3 w
    Order vs pi ∧ den R b * cost es pi ≤ num R a b * opt vs es ∧
      0 < den R b ∧ R * num R a b < (R+1) * den R b := by
  have h := close_decoded g board legal sol
  have p := opt_size g.points es
  have q := transfer_ineq p h.2 (upper_distance g board m) ratio
  exact ⟨h.1,transfer_large (Nat.le_trans large p) q,transfer_strict pos small⟩

#print axioms transfer
end LoopLock.Tours
