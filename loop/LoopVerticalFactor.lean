-- 竖段数目的乘积只依赖点数、覆盖段数、共同重量。压缩相同点不改变乘积。
import LoopTraceCount
namespace LoopLock.Counting
open LoopLock.Normal
variable {n : Int} {vs pi rs : List Int} {es : List Slot} {cap : Nat} {u : Int}

def verticalFactor (m cap p : Nat) : Nat :=
  ((fact cap)^2) * (fact (2*cap-2))^(m-p) * (fact (2*cap))^(p-1)

theorem outgoing_weight (g : Graph vs es cap) (h : side vs cap≤n) (m : u∈vs) :
    (delta n (vec n (slots vs es cap) u) zeroVec).toNat=cap := by
  have z : delta n (vec n (slots vs es cap) u) zeroVec =
      weight n (vec n (slots vs es cap) u) := by simp [delta,zeroVec,weight]
  rw [z,vec_weight (columns_fit g h),slots_degree g m,Int.toNat_ofNat]

theorem route_factor (g : Graph vs es cap) (h : side vs cap≤n) (d : distinct (u::pi))
    (sub : ∀ i, i∈u::pi → i∈vs) :
    ways n (vec n (slots vs es cap)) (vec n (slots vs es cap) u) pi=
      fact cap * (fact (2*cap-2))^(pi.length-breaksFrom es u pi) *
        (fact (2*cap))^(breaksFrom es u pi) := by
  induction pi generalizing u with
  | nil =>
    rw [ways,outgoing_weight g h (sub u (List.mem_cons_self _ _))]
    simp [breaksFrom]
  | cons v pi ih =>
    have a := sub u (List.mem_cons_self _ _)
    have b := sub v (List.mem_cons.mpr (Or.inr (List.mem_cons_self _ _)))
    have ne : u≠v := fun e => d.1 (List.mem_cons.mpr (Or.inl e))
    have z := vec_distance g (columns_fit g h) a b ne
    have s := ih d.2 (fun i m => sub i (List.mem_cons.mpr (Or.inr m)))
    have l := breaks_le es v pi
    rw [ways,s,z,breaksFrom,List.length_cons,edgeWeight,gap]
    by_cases e : adjacent es u v
    · rw [if_pos e,if_pos e,Nat.zero_add]
      have t : (2*(cap:Int)-2*1).toNat=2*cap-2 := by
        rw [Int.mul_one]
        exact Int.toNat_sub (2*cap) 2
      rw [t,show pi.length+1-breaksFrom es v pi=(pi.length-breaksFrom es v pi)+1 by omega,
        Nat.pow_succ]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    · rw [if_neg e,if_neg e]
      have t : (2*(cap:Int)-2*0).toNat=2*cap := by
        rw [Int.mul_zero,Int.sub_zero]
        exact Int.toNat_ofNat (2*cap)
      rw [t,show pi.length+1-(1+breaksFrom es v pi)=pi.length-breaksFrom es v pi by omega,
        Nat.add_comm 1,Nat.pow_succ]
      simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem vertical_factor (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (o : Order vs pi) :
    ways n (vec n (slots vs es cap)) zeroVec pi=verticalFactor vs.length cap (pieces es pi) := by
  have size := o.len g.points
  cases pi with
  | nil => rw [List.length_nil] at size; omega
  | cons u pi =>
    have a := (o.members u).mp (List.mem_cons_self _ _)
    have z := route_factor g h o.diff (fun i => (o.members i).mp)
    rw [ways,delta_zero,vec_weight (columns_fit g h),slots_degree g a,Int.toNat_ofNat,z,
      verticalFactor,←size,List.length_cons,pieces,
      show pi.length+1-(1+breaksFrom es u pi)=pi.length-breaksFrom es u pi by omega,
      show 1+breaksFrom es u pi-1=breaksFrom es u pi by omega,Nat.pow_two]
    simp only [Nat.mul_assoc]

theorem trace_factor (g : Graph vs es cap) (h : side vs cap≤n) (m : 2≤vs.length)
    (a : Order (graphRows vs cap) rs)
    (o : Order vs (squash (rs.map (graphOwn vs cap))))
    (p : pieces es (squash (rs.map (graphOwn vs cap)))=pc vs es) :
    Counts (Trace n (graphRows vs cap) (graphBits n vs es cap) zeroVec rs)
      (verticalFactor vs.length cap (pc vs es)) := by
  have t := graph_layout (es:=es) h
  have e := vertical_factor g h m o
  rw [p,ways_squash,ways_map] at e
  rw [←e]
  exact trace_count (side_size h).1 (fun i j => t.bits i j) binary_zero t.canonical
    (fun i => (a.members i).mp)

#print axioms vertical_factor
#print axioms trace_factor
end LoopLock.Counting
