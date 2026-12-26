-- SPDX-License-Identifier: MIT
-- 宽行带中每个顶点占连续编号的一组行。直接扫描顶点表，跳过不属于本顶点的整段行。
import LoopQFastV
namespace LoopLock.Quant.Program
open Family.Net Ternary
open SAT (Raw Three)
set_option maxHeartbeats 900000
variable {I : Type} {G : Family.Net I} {n : Int}

def rowsAt (v : Int) (cap : Nat) : Nat → List Int → List Int
  | _,[] => []
  | b,u::us =>
    if u=v then bands b cap ++ rowsAt v cap (b+cap) us
    else rowsAt v cap (b+cap) us

theorem block_cat (a b : List Int) (own : Int → Int) (v : Int) :
    block (a++b) own v=block a own v++block b own v := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    unfold block at *
    cases e : decide (own i=v) <;> simp [List.filter_cons,e,ih]

theorem block_same (a : List Int) (f g : Int → Int)
    (h : ∀ r, r∈a → f r=g r) (v : Int) : block a f v=block a g v := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    have k := ih (fun r m => h r (List.mem_cons_of_mem _ m))
    unfold block at *
    rw [List.filter_cons,List.filter_cons,h i (List.mem_cons_self _ _),k]

theorem block_uniform (a : List Int) (u v : Int) :
    block a (fun _ => u) v = if u=v then a else [] := by
  unfold block
  induction a with
  | nil => simp
  | cons i a ih => by_cases t : u=v <;> simp [t,List.filter_cons] at ih ⊢ <;> exact ih

theorem rowsAt_ok (v : Int) (cap b : Nat) (vs : List Int) :
    rowsAt v cap b vs = block (bands b (vs.length*cap)) (crew b cap vs) v := by
  induction vs generalizing b with
  | nil => simp [rowsAt,bands,block]
  | cons u us ih =>
    have a : ∀ r, r∈bands b cap → crew b cap (u::us) r=u :=
      fun _ m => by simp [crew,m]
    have z : ∀ r, r∈bands (b+cap) (us.length*cap) →
        crew b cap (u::us) r=crew (b+cap) cap us r := by
      intro r m
      have c := bands_diff b (cap+us.length*cap)
      rw [bands_split] at c
      have e : r∉bands b cap := fun t => (distinct_cat.mp c).2.2 r t m
      simp [crew,e]
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,bands_split,block_cat,
        block_same _ _ (fun _ => u) a,block_uniform,block_same _ _ _ z,rowsAt,ih]
    split <;> rfl

def fastRows (G : Family.Net I) (v : Int) :=
  rowsAt v 8 0 G.base ++ rowsAt v 1 G.blocks G.pins

theorem fastRows_ok (G : Family.Net I) (v : Int) :
    fastRows G v=block G.wideRows G.wideOwn v := by
  have a : ∀ r, r∈G.wideMain → G.wideOwn r=crew 0 8 G.base r :=
    fun _ m => if_pos m
  have z : ∀ r, r∈G.wideAdded → G.wideOwn r=crew G.blocks 1 G.pins r :=
    fun r m => if_neg (fun u => (distinct_cat.mp G.wideMarks_pair).2.2 r u m)
  rw [wideRows_pair,block_cat,block_same _ _ _ a,block_same _ _ _ z,fastRows,
      rowsAt_ok,rowsAt_ok,Nat.mul_one]
  rfl

end LoopLock.Quant.Program
#print axioms LoopLock.Quant.Program.fastRows_ok

