-- SPDX-License-Identifier: MIT
-- 各点的权重允许不同。相邻时比两次回零省两步，这对任意不重复的部分序列也成立。
import UncertainTabs
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

variable {n : Int} {vs pi : List Int}

theorem reorder (d : distinct vs) (p : Order vs pi) (f : Int → Int) :
    isum f pi=isum f vs := by
  have a (l : List Int) (y : Int) :
      isum (fun z => if y=z then f y else 0) l =
        f y*isum (fun z => if z=y then 1 else 0) l := by
    induction l with
    | nil => simp [isum]
    | cons z l ih =>
      by_cases h : y=z
      · subst z; simp [isum,ih,Int.mul_add]
      simp [isum,h,Ne.symm h,ih]
  have b (y : Int) (m : y∈pi) :
      isum (fun z => if y=z then f y else 0) vs=f y := by
    rw [a,isum_indicator d,if_pos ((p.members y).mp m),Int.mul_one]
  rw [←isum_ext b,isum_exchange pi vs (fun i j => if i=j then f i else 0)]
  apply isum_ext
  intro j m
  have e : (fun i => if i=j then f i else 0)=(fun i => if j=i then f j else 0) := by
    funext i
    by_cases q : i=j
    · subst i; rfl
    simp [q,Ne.symm q]
  rw [e,a,isum_indicator p.diff,if_pos ((p.members j).mpr m),Int.mul_one]

def earn (G : Net I) (v : Int) := degree (G.tabs (no I)) v - 1

theorem vec_cost (h : G.Sound) (x : I → Bool) (ge : (G.size : Int)≤n)
    {u v : Int} (hu : u∈G.vs) (hv : v∈G.vs) (ne : u≠v) :
    delta n (vec n (G.tabs x) u) (vec n (G.tabs x) v)=
      G.earn u+G.earn v+2*(gap (G.edges x) u v : Int) := by
  have ok : ((G.tabs x).length : Int)≤n := by rw [tab_len]; exact ge
  let ss := G.tabs x
  let f := fun c : Int => entry ss (shared u v) (c%n).toNat
  have e : total n.toNat (fun c =>
      norm (vec n ss u c-vec n ss v c)+2*f c) =
      total n.toNat (fun c => vec n ss u c+vec n ss v c) := by
    apply total_ext
    intro c _ _
    rw [norm_delta_bit _ _ (vec_binary n ss u c) (vec_binary n ss v c)]
    dsimp only [vec,f,entry]
    cases ss.get? (c%n).toNat with
    | none => simp
    | some s => simp only [shared]; omega
  rw [total_add,total_double,total_add] at e
  have a : total n.toNat f=edgeWeight (G.edges x) u v :=
    (total_entry ok _).trans (shared_total h x ne)
  have b : total n.toNat (vec n ss u)=degree (G.tabs (no I)) u :=
    (total_entry ok _).trans (digit h x hu)
  have c : total n.toNat (vec n ss v)=degree (G.tabs (no I)) v :=
    (total_entry ok _).trans (digit h x hv)
  rw [a,b,c] at e
  change total n.toNat (fun j => norm (vec n ss u j-vec n ss v j)) = _
  have g := gap_weight (G.edges x) u v
  unfold earn; omega

theorem from_cost (h : G.Sound) (x : I → Bool) (ge : (G.size : Int)≤n)
    {u : Int} (d : distinct (u::pi)) (s : ∀ i, i∈u::pi → i∈G.vs) :
    travel n (vec n (G.tabs x)) (vec n (G.tabs x) u) pi =
      G.earn u+1+2*isum G.earn pi+2*(breaksFrom (G.edges x) u pi : Int) := by
  induction pi generalizing u with
  | nil =>
    have ok : ((G.tabs x).length : Int)≤n := by rw [tab_len]; exact ge
    rw [travel_nil,vec_weight ok,digit h _ (s _ (List.mem_cons_self _ _)),isum,breaksFrom,earn]
    omega
  | cons v pi ih =>
    have hv : ∀ i, i∈v::pi → i∈G.vs := fun i m => s i (List.mem_cons_of_mem _ m)
    have hu := s _ (List.mem_cons_self _ _)
    have ne : u≠v := fun e => d.1 (List.mem_cons.mpr (Or.inl e))
    have m := hv _ (List.mem_cons_self _ _)
    rw [travel_cons,vec_cost h _ ge hu m ne,ih d.2 hv,isum,breaksFrom]
    omega

theorem walk_cost (h : G.Sound) (x : I → Bool) (ge : (G.size : Int)≤n)
    (d : distinct pi) (s : ∀ i, i∈pi → i∈G.vs) :
    travel n (vec n (G.tabs x)) zeroVec pi =
      2*isum G.earn pi+2*(pieces (G.edges x) pi : Int) := by
  cases pi with
  | nil =>
    rw [travel_nil]
    have z : norm 0=0 := by decide
    simp [weight,zeroVec,isum,pieces,z,total_zero]
  | cons v pi =>
    have ok : ((G.tabs x).length : Int)≤n := by rw [tab_len]; exact ge
    rw [travel_cons,delta_zero,vec_weight ok,digit h _ (s _ (List.mem_cons_self _ _)),
      from_cost h _ ge d s,isum,earn]
    simp only [pieces]
    omega

def absolute (G : Net I) := isum G.earn G.vs

theorem full_cost (h : G.Sound) (x : I → Bool) (ge : (G.size : Int)≤n)
    (ord : Order G.vs pi) :
    travel n (vec n (G.tabs x)) zeroVec pi =
      2*G.absolute+2*(pieces (G.edges x) pi : Int) := by
  rw [walk_cost h _ ge ord.diff (fun i => (ord.members i).mp),reorder h.diff ord,absolute]

theorem small_earn (h : G.Sound) {v : Int} (m : v∈G.base) : G.earn v≤7 := by
  have e := bound h m (no I)
  unfold earn; omega

theorem unit_earn (h : G.Sound) {v : Int} (m : v∈G.pins) : G.earn v=1 := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rw [earn,pin_degree h]; rfl

theorem total_lt {l : List Int} (f : Int → Int) (c : Int) (p : ∀ i, i∈l → f i≤c) :
    isum f l≤c*(l.length : Int) := by
  induction l with
  | nil => simp [isum]
  | cons i l ih =>
    have x := p i (List.mem_cons_self _ _)
    have y := ih (fun j m => p j (List.mem_cons_of_mem _ m))
    rw [isum,List.length_cons,Nat.succ_eq_add_one,Int.ofNat_add,Int.mul_add]
    simp only [Int.ofNat_one,Int.mul_one]; omega

#print axioms full_cost
end LoopLock.Family.Net

