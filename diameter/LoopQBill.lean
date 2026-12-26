-- SPDX-License-Identifier: MIT
-- 费用只需顶点数、任一选择图的边数和通用位数。每个附加的单点列计一次，避免把环当作两次。
import SignedSize
import LoopQMSize
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I}

theorem pins_present (h : G.Sound) (i : I) : G.pin i∈G.vs :=
  mem_cat.mpr (.inr (h.chosen i))

theorem ends_present (h : G.Sound) (i : I) (b : Bool) : G.dest i b∈G.vs :=
  mem_cat.mpr (.inl (h.target _ _))

theorem point_sum (h : G.Sound) {v : Int} (a : v∈G.vs) :
    isum (fun u => bit u (v,v)) G.vs=1 := by
  have e : (fun u => bit u (v,v))=(fun u => if u=v then 1 else 0) := by
    funext u; simp [bit]
  rw [e,isum_indicator h.diff,if_pos a]

def col (vs : List Int) (s : Slot) := isum (fun u => bit u s) vs

theorem twin_sum (h : G.Sound) (x : I → Bool) (i : I) :
    isum (col G.vs) (G.twin x i)=3 := by
  have p := pins_present h i
  have o := ends_present h i false
  have t := ends_present h i true
  have a : col G.vs (G.pin i,G.dest i false)=2 :=
    bit_sum_eq h.diff ⟨p,o,h.notPin i i false⟩
  have b : col G.vs (G.pin i,G.dest i true)=2 :=
    bit_sum_eq h.diff ⟨p,t,h.notPin i i true⟩
  have c : col G.vs (G.dest i false,G.dest i false)=1 := point_sum h o
  have d : col G.vs (G.dest i true,G.dest i true)=1 := point_sum h t
  cases e : x i <;> simp [twin,e,isum,a,b,c,d]

theorem signed_addons_sum (h : G.Sound) (x : I → Bool) (l : List I) :
    isum (col G.vs) (G.addons x l)=3*(l.length : Int) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [addons,isum_cat,twin_sum h,ih,List.length_cons]
    omega

theorem core_sum (h : G.Sound) : isum (col G.vs) G.core = 2*(G.core.length : Int) := by
  have e : ∀ s, s∈G.core → col G.vs s=2 := by
    intro s m
    exact bit_sum_eq h.diff ((h.graphs (no I)).endpoints _ (mem_cat.mpr (.inl m)))
  rw [isum_ext (g:=fun _ => 2) e,isum_const,Int.mul_comm]

theorem gross (h : G.Sound) :
    G.absolute=2*(G.core.length : Int)+3*(G.ids.length : Int)-(G.vs.length : Int) := by
  have e : G.absolute+(G.vs.length : Int)=isum (degree (G.tabs (no I))) G.vs := by
    have a := isum_add G.earn (fun _ => 1) G.vs
    have b : (fun v => G.earn v+1)=degree (G.tabs (no I)) := by
      funext v
      rw [earn]; omega
    rw [b,isum_const,Int.mul_one] at a
    exact a.symm
  unfold degree at e
  rw [isum_exchange] at e
  change _=isum (col G.vs) (G.tabs (no I)) at e
  rw [tabs,isum_cat,core_sum h,signed_addons_sum h] at e
  omega

theorem closed_forms (h : G.Sound) (x : I → Bool) :
    G.H+7*G.ids.length=8*G.vs.length ∧
    G.wideSide=48*(G.vs.length : Int)-42*(G.ids.length : Int)+1 ∧
    G.K=6*(G.vs.length : Int)+4*((G.edges x).length : Int)-5*(G.ids.length : Int)+2 := by
  have u := gross h
  rw [K,wideSide,edges,List.length_append,List.length_map]
  rw [vs,List.length_append,pins,List.length_map] at u
  rw [H,blocks,vs,List.length_append,pins,List.length_map]
  omega

end LoopLock.Family.Net

namespace LoopLock.Quant
open Family.Net
open SAT (Raw Three names)

theorem tight_side (q : Nat) {cs : Raw} (h : Three cs) :
    (net cs q).wideSide+432*(lost cs : Int) =
      2160*(cs.length : Int)+1008*((names cs).length : Int)+4134*(q : Int)+1297 := by
  have a := (closed_forms (sound q h) (no _)).2.1
  have b := exact_count q h
  have c : (net cs q).ids.length=q := ids_len q
  omega

theorem middle_side (q d : Nat) {cs : Raw} (h : Three cs) :
    (net (Middle.wrap cs q d) (Middle.dim q d)).wideSide+432*(lost cs : Int)=
      7344*(cs.length : Int)+1008*((names cs).length : Int)+
      24870*(Middle.dim q d : Int)+4465 := by
  have a := (closed_forms (sound (Middle.dim q d) (Middle.three h q d)) (no _)).2.1
  have b := Middle.exact_words q d h
  have c : (net (Middle.wrap cs q d) (Middle.dim q d)).ids.length=Middle.dim q d :=
    ids_len _
  omega

end LoopLock.Quant
#print axioms LoopLock.Family.Net.closed_forms
#print axioms LoopLock.Quant.tight_side
#print axioms LoopLock.Quant.middle_side

