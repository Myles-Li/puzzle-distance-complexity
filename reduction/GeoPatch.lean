-- SPDX-License-Identifier: MIT
import GeoNetwork

/-!
右下角上方的独立六步回路。几何网络仍从原空格独立出发，
两遍均不读取四个保留格。此文件不把回路接入 Network。
-/
namespace Geo
namespace Patch
open ClearRows Nest
variable {n q : Nat} {v : XY}

def zone (n : Nat) (v : XY) :=
  (n:Int)-2≤v.1 ∧ v.1≤(n:Int)-1 ∧ (n:Int)-1≤v.2 ∧ v.2≤(n:Int)

def cut (n : Nat) : XY := ((n:Int)-1,(n:Int))
def tr (n : Nat) : XY := ((n:Int)-2,(n:Int))
def tl (n : Nat) : XY := ((n:Int)-2,(n:Int)-1)
def bl (n : Nat) : XY := ((n:Int)-1,(n:Int)-1)

def step (a b : XY) : Flow := fun v => if v=b then ⟨a,1⟩ else ⟨v,0⟩

def six (n : Nat) :=
  compose (step (n,n) (cut n)) (compose (step (cut n) (tr n))
    (compose (step (tr n) (tl n)) (compose (step (tl n) (bl n))
      (compose (step (bl n) (cut n)) (step (cut n) (n,n))))))

/-- 空格原位没有数字，规范化为不动且零费用。 -/
def kick (n : Nat) : Flow := fun v =>
  if v=((n:Int),(n:Int)) then ⟨v,0⟩ else six n v

theorem step_ok {a b : XY} (inb : InBoard n b) (adj : Adj a b) :
    Sound n a b (step a b) := by
  have eq : step a b=line a b := by funext z; exact (line_adj adj z).symm
  rw [eq]
  exact @sound_step n a b inb adj

theorem six_ok (size : 6≤n) : Sound n (n,n) (n,n) (six n) := by
  unfold six
  apply Sound.join (b:=cut n)
  · apply step_ok <;> simp [InBoard,Adj,cut] <;> omega
  apply Sound.join (b:=tr n)
  · apply step_ok <;> simp [InBoard,Adj,cut,tr] <;> omega
  apply Sound.join (b:=tl n)
  · apply step_ok <;> simp [InBoard,Adj,tr,tl] <;> omega
  apply Sound.join (b:=bl n)
  · apply step_ok <;> simp [InBoard,Adj,tl,bl] <;> omega
  apply Sound.join (b:=cut n)
  all_goals apply step_ok <;> simp [InBoard,Adj,bl,cut] <;> omega

theorem sound_kick (size : 6≤n) : Sound n (n,n) (n,n) (kick n) := by
  intro T l clean all x ok start
  obtain ⟨y,hy,blank,whereAt,path⟩ := six_ok size l clean all x ok start
  have eq (i : T) : kick n (x.1 i)=six n (x.1 i) := by
    rw [kick,if_neg]
    rw [←start]
    exact ok.1.apart _
  refine ⟨y,hy,blank,fun i => by rw [eq]; exact whereAt i,?_⟩
  simp only [eq]
  exact path

theorem zone_iff :
    zone n v ↔ v=cut n ∨ v=tr n ∨ v=tl n ∨ v=bl n := by
  obtain ⟨a,b⟩ := v
  simp only [zone,cut,tr,tl,bl,Prod.mk.injEq]
  omega

theorem kick_off (_size : 6≤n) (off : ¬zone n v) : kick n v=⟨v,0⟩ := by
  rw [zone_iff] at off
  simp only [not_or] at off
  by_cases h : v=((n:Int),(n:Int))
  · exact if_pos h
  simp [kick,six,h,compose,step,off.1,off.2.1,off.2.2.1,off.2.2.2]

theorem kick_table (n : Nat) :
    kick n (cut n) = ⟨cut n,2⟩ ∧ kick n (tr n)=⟨bl n,2⟩ ∧
    kick n (tl n)=⟨tr n,1⟩ ∧ kick n (bl n)=⟨tl n,1⟩ := by
  have a : (n:Int)-1 ≠ n := by omega
  have b : (n:Int)-2 ≠ n := by omega
  have c : (n:Int)-1 ≠ (n:Int)-2 := by omega
  simp [kick,six,compose,step,cut,tr,tl,bl,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]

theorem kick_in (_size : 6≤n) (inside : zone n v) :
    zone n (kick n v).pos ∧ (kick n v).cost=md v (kick n v).pos+(if v=cut n then 2 else 0) := by
  obtain ⟨a,b,c,d⟩ := kick_table n
  rcases zone_iff.mp inside with rfl|rfl|rfl|rfl <;>
    rw [show kick n _ = _ from by first | exact a | exact b | exact c | exact d] <;>
    simp [zone,cut,tr,tl,bl,md] <;> repeat' first | omega | split

theorem kick_change (_size : 6≤n) : ∃ v, zone n v ∧ (kick n v).pos≠v := by
  refine ⟨tr n,zone_iff.mpr (.inr (.inl rfl)),?_⟩
  rw [(kick_table n).2.1]
  simp [tr,bl]


def Ready (n q : Nat) : Prop :=
  ∃ (stop : XY) (out : Flow), ∀ p : Nat → Perm q, ∃ (mid : XY) (f g : Flow),
    Sound n (n,n) mid f ∧ Sound n mid stop g ∧ mid≠(n,n) ∧
    (∀ v, compose f g v=out v) ∧ (∀ v,(out v).cost=md v (out v).pos) ∧
    (∀ v,zone n v → out v=⟨v,0⟩) ∧ (∀ v,zone n v → f v=⟨v,0⟩) ∧
    (∀ j : Nat, j<q → ∀ i : Fin q, (f (3+8*(j:Int)+1,144*(q:Int)+1+4*(i.val:Int))).pos=
      (3+8*(j:Int)+2,140*(q:Int)+4*(((p j).to i).val:Int)))

theorem start_off (size : 6≤n) {h : Int} (hi : h≤(n:Int)) (hv : zone n v) :
    start n h v=⟨v,0⟩ := by
  unfold zone at hv
  have a : line (n,n) (n,1) v=⟨v,0⟩ := by
    rw [line_left (by omega),if_neg]
    omega
  rw [start,idle_before a,line_up hi,if_neg]
  omega

theorem second_off {f g out : Flow} (full : ∀ v, compose f g v=out v)
    (all : ∀ v,zone n v → out v=⟨v,0⟩) (first : ∀ v,zone n v → f v=⟨v,0⟩)
    (hv : zone n v) : g v=⟨v,0⟩ := by
  have eq := full v
  rw [idle_before (first v hv),all v hv] at eq
  exact eq

theorem ready (two : 2≤q) (fit : 256*q≤n)
    (bands : ∀ a : Int, 3≤a → a+6≤n → Ribbon n q a) : Ready n q := by
  have top : edge q<(n:Int)-2 := by unfold edge; omega
  have enough : edge q≤(n:Int) := by omega
  obtain ⟨t,spec⟩ := tape_all (by omega : 3≤n) enough bands q (Nat.le_refl _)
  refine ⟨(edge q,3),compose (start n (edge q)) t,?_⟩
  intro p
  obtain ⟨f,g,hf,hg,above,seal,short,e,read⟩ := spec p
  refine ⟨(1,1),compose (start n (edge q)) f,g,?_,hg,?_,?_,
    start_metric (by omega) (by omega) seal short,?_,?_,start_reads (by omega) enough read⟩
  · apply Sound.join (b:=(edge q,1))
    · apply sound_start <;> first | assumption | (unfold edge; omega) | omega
    exact @hf
  · simp
    omega
  · intro v
    rw [compose_assoc,e]
  · intro v hv
    rw [idle_before (start_off (by omega) enough hv)]
    exact seal.1 _ (.inl (by unfold zone at hv; omega))
  intro v hv
  rw [idle_before (start_off (by omega) enough hv)]
  exact above v (by unfold zone at hv; omega)

#print axioms sound_kick
#print axioms kick_off
#print axioms kick_in
#print axioms kick_change
#print axioms ready

end Patch
end Geo
