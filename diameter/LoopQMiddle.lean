-- SPDX-License-Identifier: MIT
-- 中心层重复码的三槽归约。只有合法码字才调用原公式，所有其他输入直接填入见证。
import LoopQMWitness
namespace LoopLock.Quant.Middle
open Guard (Val hamming count count_cut count_congr count_const)
open SAT (Raw Clause Literal Three)
set_option maxHeartbeats 900000
variable {q d : Nat}

def freeWitness (cs : Raw) (y : Guard.Word (dim q d)) : Val :=
  witness cs y (Guard.fill (read y))

theorem automatic (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) (a : ¬Matches y) :
    (∀ i : Fin (dim q d), freeWitness cs y i.val=y i) ∧
      Valid (wrap cs q d) (freeWitness cs y) :=
  witness_ok cs y _ hd (Guard.fill_ok _) (fun e => (a e).elim)

theorem accepts (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) :
    Accept (wrap cs q d) y ↔ (Matches y → Accept cs (read y)) := by
  constructor
  · rintro ⟨v,e,m⟩ a
    obtain ⟨u,b⟩ := (Guard.valid_cat _ _ _).mp m
    have t := forces hd y e a _ (Nat.le_refl _) u
    refine ⟨_,?_,Guard.extract q (dim q d) (dim q d) t b⟩
    intro i
    have h := dim_lb q hd
    have f : i.val<dim q d := by unfold dim; omega
    rw [Guard.orig_low,read,Guard.get,dif_pos f]
    exact e ⟨i.val,f⟩
  intro h
  by_cases a : Matches y
  · obtain ⟨v,e,u⟩ := h a
    exact ⟨_,witness_ok cs y v hd e (fun _ => u)⟩
  exact ⟨_,automatic cs hd y a⟩

theorem pack_accept (cs : Raw) (hd : 1≤d) (x : Guard.Word q) :
    Accept (wrap cs q d) (pack d x) ↔ Accept cs x := by
  rw [accepts cs hd,read_pack hd]
  exact ⟨fun h => h (pack_matches hd x),fun a _ => a⟩

theorem bad_iff (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) :
    ¬Accept (wrap cs q d) y ↔ y=pack d (read y) ∧ ¬Accept cs (read y) := by
  rw [accepts cs hd,←matches_iff hd]
  constructor
  · intro h
    by_cases a : Matches y
    · exact ⟨a,fun t => h (fun _ => t)⟩
    exact (h (fun t => (a t).elim)).elim
  exact fun h t => h.2 (t h.1)

def add (cs : Raw) (hd : 1≤d) (x : Guard.Bad cs q) :
    Guard.Bad (wrap cs q d) (dim q d) :=
  ⟨pack d x.val,fun h => x.property ((pack_accept cs hd x.val).mp h)⟩

def drop (cs : Raw) (hd : 1≤d) (y : Guard.Bad (wrap cs q d) (dim q d)) : Guard.Bad cs q :=
  ⟨read y.val,((bad_iff cs hd y.val).mp y.property).2⟩

theorem bad_bijection (cs : Raw) (q : Nat) (hd : 1≤d) :
    (∀ x : Guard.Bad cs q, drop cs hd (add cs hd x)=x) ∧
    (∀ y : Guard.Bad (wrap cs q d) (dim q d), add cs hd (drop cs hd y)=y) := by
  refine ⟨fun x => Subtype.eq (read_pack hd x.val),fun y => ?_⟩
  exact Subtype.eq ((bad_iff cs hd y.val).mp y.property).1.symm

theorem scaled (cs : Raw) (hd : 1≤d) (x z : Guard.Bad cs q) :
    hamming (add cs hd x).val (add cs hd z).val=2*d*hamming x.val z.val :=
  distances d x.val z.val

theorem forall_iff (cs : Raw) (q : Nat) (hd : 1≤d) :
    (∀ y : Guard.Word (dim q d), Accept (wrap cs q d) y) ↔
    ∀ x : Guard.Word q, Accept cs x := by
  refine ⟨fun h x => (pack_accept cs hd x).mp (h _),?_⟩
  exact fun h y => (accepts cs hd y).mpr (fun _ => h _)

theorem center_only (hd : 1≤d) {y : Guard.Word (dim q d)} (a : Matches y) (b : Bool) :
    hamming y (fun _ => b)=d*q := by
  have e := central d (read y) b
  rw [←(matches_iff hd y).mp a] at e
  exact e

theorem off_layer (cs : Raw) (hd : 1≤d) (y : Guard.Word (dim q d)) (b : Bool)
    (far : hamming y (fun _ => b)≠d*q) :
    (∀ i : Fin (dim q d), freeWitness cs y i.val=y i) ∧
      Valid (wrap cs q d) (freeWitness cs y) :=
  automatic cs hd y (fun a => far (center_only hd a b))

theorem endpoint (cs : Raw) (hq : 1≤q) (hd : 1≤d) (b : Bool) :
    Accept (wrap cs q d) (fun _ : Fin (dim q d) => b) := by
  have a := dim_lb q hd
  exact ⟨_,off_layer (q:=q) cs hd _ b (by rw [Guard.hamming_self]; omega)⟩

end LoopLock.Quant.Middle
#print axioms LoopLock.Quant.Middle.accepts
#print axioms LoopLock.Quant.Middle.bad_bijection
#print axioms LoopLock.Quant.Middle.scaled
#print axioms LoopLock.Quant.Middle.forall_iff
#print axioms LoopLock.Quant.Middle.off_layer
#print axioms LoopLock.Quant.Middle.endpoint

