-- 旧的欧拉秩评估到箱和角色。再乘 2R 后加自由坐标，跨微箱的重启按 s 而非 b 收费。
import sparse.CrossCut
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}

variable (f : Cuts G Z)

noncomputable def core (q : Stub) := {q with burst:=f.part q.burst}

noncomputable def number (k R : Nat) (q : Stub) :=
  block (2*R) ((core f q).rank k) q.serial

def priceCap (k R Z : Nat) := cap k Z*(2*R)

noncomputable def index (k R i : Nat) :=
  if i<live k R G then number f k R (decode k R i) else priceCap k R Z

noncomputable def arrival (k R i : Nat) := index f k R (mate k R G i)

noncomputable def date (k R i : Nat) := f.part (stamp k R G i)

noncomputable def group (k R i : Nat) :=
  if i<live k R G then block 2 (date f k R i) (decode k R i).owner else Z*2

theorem core_ok (o : q.valid k R G) : (core f q).valid k R Z :=
  ⟨(f.inside o.1).1,o.2⟩

theorem number_lt (o : q.valid k R G) : number f k R q < priceCap k R Z :=
  bgrow (Stub.rank_cap (core_ok f o)) (by have := o.2.2.1;omega)

theorem number_le (o : p.valid k R G) (e : number f k R q ≤ number f k R p) :
    (core f q).rank k≤(core f p).rank k := by
  by_cases bad : (core f p).rank k<(core f q).rank k
  · have z := bsep bad (show p.serial<2*R by have := o.2.2.1;omega) q.serial
    exact False.elim (Nat.not_lt_of_ge e z)
  omega

theorem cap_bound (g : Full k R G) (i : Nat) : index f k R i≤priceCap k R Z := by
  unfold index
  split
  · rename_i a;exact Nat.le_of_lt (number_lt f (g.stub a))
  omega

theorem date_live (i : Nat) : date f k R i<Z ↔ i<live k R G := by
  unfold date stamp
  split
  · rename_i a
    have g : 0<batch k R := Nat.pos_of_mul_pos_left
      (show 0<G*batch k R from Nat.lt_of_le_of_lt (Nat.zero_le _) a)
    exact iff_of_true (f.inside ((Nat.div_lt_iff_lt_mul g).mpr a)).1 a
  rw [Cuts.part,dif_neg (Nat.lt_irrefl _)]
  omega

theorem earlier (g : Full k R G) (e : index f k R i≤index f k R j) :
    date f k R i≤date f k R j := by
  by_cases hj : j<live k R G
  · have smaller := number_lt f (g.stub hj)
    rw [index,index,if_pos hj] at e
    split at e
    · rename_i hi
      have h := number_le f (g.stub hj) e
      have start := core_ok f (g.stub hi)
      have finish := core_ok f (g.stub hj)
      have z : (core f (decode k R i)).burst≤(core f (decode k R j)).burst := by
        by_cases bad : (core f (decode k R j)).burst < (core f (decode k R i)).burst
        · have := Stub.top finish start bad
          have := gap_pos g.kpos
          have := g.kpos
          omega
        omega
      rw [date,date,stamp,stamp,if_pos hi,if_pos hj]
      exact z
    omega
  -- 先对脱离实段的编号单独化简。
  all_goals
    have z : date f k R j=Z := by
      rw [date,stamp,if_neg hj,Cuts.part,dif_neg (Nat.lt_irrefl _)]
    rw [z]
    by_cases hi : i<live k R G
    · exact Nat.le_of_lt ((date_live f i).mpr hi)
    rw [date,stamp,if_neg hi,Cuts.part,dif_neg (Nat.lt_irrefl _)]
    omega

theorem group_code (g : Full k R G) (i : Nat) :
    group f k R i/2=date f k R i := by
  unfold group
  split
  · rename_i hi;exact bdiv (g.stub hi).2.1 _
  rename_i hi
  rw [date,stamp,if_neg hi,Cuts.part,dif_neg (Nat.lt_irrefl _)]
  omega

structure Rooted (T U : Tree M h) (k R : Nat) : Prop where
  equal : ∀ x y, x<M → y<M → T.seat 0 x=U.seat 0 y → group f k R x=group f k R y

noncomputable def stops (z : Rooted f T U k R) (g : Full k R G) (fit : live k R G≤M) :
    Stops T U (priceCap k R Z) where
  time := date f k R
  src := index f k R
  dst := arrival f k R
  order := fun _ _ ij jm => f.mono (g.order M _ _ ij jm)
  closed := fun x => ((mates g fit).total_eq (Euler.occurs (index f k R) x)).symm
  bounded := fun _ _ => cap_bound f g _
  shared := by
    intro i j hi hj e
    rw [←group_code f g i,←group_code f g j,z.equal _ _ hi hj e]
  monotone := by
    intro i j _ _ e
    have w := earlier f g (i:=i) (j:=mate k R G j) e
    rw [date,date,g.stamped] at w
    exact w

#print axioms stops
end Ticket.Fold

