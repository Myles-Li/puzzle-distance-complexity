-- SPDX-License-Identifier: MIT
-- 编译出的三次图规模与总路径长度。上界用输入条数和门数直接表示。
import RibbonBlueprint
import RibbonLength
namespace AIG.Frame
open DirectedTRVB RibbonLayout
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}

def originals (is : Enum I) (gs : Enum G) :=
  52 + 8*is.seq.length + 98*gs.seq.length

def pairsTotal (is : Enum I) (gs : Enum G) (c : Nat) :=
  originals is gs + 4*AIG.ports is gs + 20*c

theorem base_size (is : Enum I) (gs : Enum G) (z : I) :
    (Bosboom.vertices (inputs is gs z) (AIG.constraints is gs)).seq.length =
      originals is gs := by
  rw [Bosboom.vertices_len,inputs,Ribbon.prioritize_len,(AIG.sizes is gs).1,
    (AIG.sizes is gs).2,originals]
  omega

theorem packet_size (b : Blueprint d is gs z) :
    b.names.seq.length + 1 = originals is gs + 4*(b.q.plan.ties+b.q.plan.columns) := by
  letI := b.q.eq
  dsimp only [Blueprint.names,Bosboom.labels]
  rw [AIG.len_remove,b.q.plan.size,base_size]

theorem exact_pairs (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :
    (blueprint d is gs z).names.seq.length + 1 = pairsTotal is gs (grid d is gs z).length := by
  have b := packet_size (blueprint d is gs z)
  obtain ⟨ha,hc⟩ := exact_plan d is gs z
  have changeBoth {v h i e a b : Nat} (p : v+1=h+4*(a+b))
      (p₁ : a=i+4*e) (p₂ : b=e) : v+1=h+4*i+20*e := by omega
  exact changeBoth b ha hc

theorem columns_bound (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :
    2*(grid d is gs z).length + AIG.ports is gs ≤ AIG.ports is gs * AIG.ports is gs :=
  RibbonLayout.Frame.aigCount d is gs z

theorem pairs_bound (d : Circuit I G) (is : Enum I) (gs : Enum G) (z : I) :
    let m := AIG.ports is gs
    (blueprint d is gs z).names.seq.length + 1 + 6*m ≤ originals is gs + 10*(m*m) := by
  have arithmetic {v n i e : Nat} (p : v+1=n+4*i+20*e) (q : 2*e+i≤i*i) :
      v+1+6*i≤n+10*(i*i) := by omega
  exact arithmetic (exact_pairs d is gs z) (columns_bound d is gs z)
end AIG.Frame

