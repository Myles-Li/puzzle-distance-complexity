-- SPDX-License-Identifier: MIT
-- 对任意一元尺寸门及任意步数单调语义，从实际带正负号的析取归约构造 SAT 搜索。
import SizeCompile
set_option maxHeartbeats 700000
set_option maxRecDepth 4096

namespace SizeGate
open Mode Threshold
variable {P : Pred} {F : Ask} {u : Mode} {L a s : Nat}

def search (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) (j : Nat) :=
  frontier [] (child false) (child true) d (lines C F u L a s) j

def runSAT (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) :=
  takeWitness C (search C F u L a s d C.vars)

def Correct (C : Circuit) (result : Option Bits) :=
  (SAT C ↔ ∃ w, result=some w) ∧
  (∀ w, result=some w → w.length=C.vars ∧ test C w=true)

def KeysFit (C : Circuit) (F : Ask) (u : Mode) (L a s : Nat) (d : Nat → Nat) :=
  ∀ j, j≤C.vars → ∀ x : Bits, x.length=j → ∀ z∈F (restrict C x),
    (compile u L a s z).1<2^(d j)

theorem search_ok (C : Circuit) (d : Nat → Nat) (h : Reduces P u F) (mono : Up P)
    (lo : Low P u a s) (bound : lengthBound C F L) (keys : KeysFit C F u L a s d) :
    Correct C (runSAT C F u L a s d) ∧
    ∀ j, j≤C.vars →
      (search C F u L a s d j).length≤2^j ∧
      (search C F u L a s d j).length≤2^(d j) ∧
      ∀ x∈search C F u L a s d j, x.length=j := by
  have lim : ∀ j, j≤C.vars → ∀ x : Bits, x.length=j → ∀ r∈lines C F u L a s j x,
      r.1<2^(d j) := by
    intro j hj x hx r hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
    exact keys j hj x hx z hz
  have logic := lines_ok C F h lo bound
  have mon := meaning_mono mono L
  have fw := frontier_ok [] (child false) (child true) d (lines C F u L a s)
    (meaning P L) mon (feasible C.vars (test C)) (fun j x => x.length=j) C.vars rfl
    (fun j hj x hx => ⟨by simp [child,hx],by simp [child,hx],split_feasible _ _ _ _ hj hx⟩)
    lim logic
  have check := witness_decision _ _ d _ _ mon lim logic
  constructor
  · constructor
    · unfold runSAT; rw [takeWitness_exists C]
      exact check.1.symm
    intro w e
    obtain ⟨m,ok⟩ := takeWitness_sound C _ w e
    exact ⟨(fw _ (Nat.le_refl _)).2.2.1 w m,ok⟩
  intro j hj
  exact ⟨(fw j hj).1,(fw j hj).2.1,(fw j hj).2.2.1⟩

def unaryBits (L : Nat) (_ : Nat) := width (2*L+1)
def unarySolve (C : Circuit) (F : Ask) (L : Nat) :=
  runSAT C F unary L 0 0 (unaryBits L)
def unaryLayer (C : Circuit) (F : Ask) (L j : Nat) :=
  search C F unary L 0 0 (unaryBits L) j

theorem unary_cap (L j : Nat) : 2^(unaryBits L j)≤4*L+2 := by
  unfold unaryBits width
  rw [Nat.pow_succ]
  have h := Nat.log2_self_le (show 2*L+1≠0 by omega)
  omega

-- 输出是一条真实满足赋值，或无解。算法完全不接受 P 或 D 为参数。
theorem unary_search (C : Circuit) (h : Reduces P unary F) (mono : Up P)
    (bound : lengthBound C F L) :
    Correct C (unarySolve C F L) ∧ ∀ j, j≤C.vars →
      (unaryLayer C F L j).length≤min (2^j) (4*L+2) ∧
      ∀ x∈unaryLayer C F L j, x.length=j := by
  have keys : KeysFit C F unary L 0 0 (unaryBits L) := by
    intro j _ x _ z hz
    exact Nat.lt_of_le_of_lt (unary_key z (bound _ (size_restrict C x) _ hz)) (in_width _)
  obtain ⟨ok,all⟩ := search_ok C _ h mono (free_low _ _ _) bound keys
  refine ⟨ok,?_⟩
  intro j hj
  obtain ⟨lo,hi,v⟩ := all j hj
  exact ⟨Nat.le_min.mpr ⟨lo,Nat.le_trans hi (unary_cap L j)⟩,v⟩

-- 特化到一次多一归约。归约可输出任意长度的规范二进制 k 或畸形串。
theorem unary_karp (C : Circuit) {D : Nat → Nat} {f : Circuit → Tape}
    (h : Karp (threshold D) unary f)
    (bound : ∀ B, size B≤size C → (f B).length≤L) :
    Correct C (unarySolve C (direct f) L) ∧ ∀ j, j≤C.vars →
      (unaryLayer C (direct f) L j).length≤4*L+2 := by
  have b : lengthBound C (direct f) L := by
    intro B hb z hz
    have e : z=⟨true,f B⟩ := by simpa [direct] using hz
    subst z; exact bound _ hb
  obtain ⟨ok,fw⟩ := unary_search C (direct_ok h) (threshold_up D) b
  exact ⟨ok,fun j hj => Nat.le_trans (fw j hj).1 (Nat.min_le_right _ _)⟩

-- 双二进制：先按位长下界去掉显然不可能的查询，再数实际剩余尺寸。
def depths (L : Nat → Nat) (s a j : Nat) := (L j+s+a)/(a+1)+1

theorem key_compact {d : Nat} (z : Lit) (hl : z.word.length≤d) (L a s : Nat) :
    (compile binary L a s z).1 < 2^((d+s+a)/(a+1)+1) := by
  rcases binary_key z L a s with c|⟨n,k,r,lo,e⟩
  · apply Nat.lt_of_le_of_lt c
    exact Nat.pow_lt_pow_of_lt (n:=0) (by decide : 1<2) (Nat.succ_pos _)
  have eq := Nat.mod_add_div (d+s+a) (a+1)
  have lt := Nat.mod_lt (d+s+a) (show 0<a+1 by omega)
  have kb : width n+width k+s≤(a+1)*((d+s+a)/(a+1)) := by omega
  exact Nat.lt_of_le_of_lt r (signed_key (active_key (in_width n) (in_width k) lo kb))

def levelBound (C : Circuit) (F : Ask) (l : Nat → Nat) :=
  ∀ j, j≤C.vars → ∀ x : Bits, x.length=j → ∀ z∈F (restrict C x), z.word.length≤l j

theorem binary_search (C : Circuit) (l : Nat → Nat) {D : Nat → Nat}
    (h : Reduces (threshold D) binary F) (lo : Lower D a s)
    (bound : lengthBound C F L) (levels : levelBound C F l) :
    Correct C (runSAT C F binary L a s (depths l s a)) ∧
    ∀ j, j≤C.vars →
      (search C F binary L a s (depths l s a) j).length≤2^j ∧
      (search C F binary L a s (depths l s a) j).length≤2^(depths l s a j) ∧
      ∀ x∈search C F binary L a s (depths l s a) j, x.length=j :=
  search_ok C _ h (threshold_up D) (lower_low lo) bound
    (fun j hj x hx z hz => key_compact z (levels j hj x hx z hz) _ _ _)

end SizeGate
#print axioms SizeGate.unary_search
#print axioms SizeGate.unary_karp
#print axioms SizeGate.binary_search
