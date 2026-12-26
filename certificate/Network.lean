-- SPDX-License-Identifier: MIT
-- 把下界侧 Junction.Tree 的接入次序编译成精确计数的外格连接。
import Outlets

namespace Upper.Network
open TileCharge Units Pipe Side

variable {g : Junction.Net} {u : Junction.Tubes} {vs : List Nat} {v : Nat}
  {D : Nat} {chart : Nat → Router} {bank : Nat → Net} {s : Net}

theorem drop_absent {i : Nat} (no : i ∉ u) : Junction.dropId i u = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp at no
    rw [Junction.dropId,if_neg no.1,ih no.2]

theorem remains {xs : List Nat} (no : ∀ i, i ∈ xs → i ∉ u) : Junction.unvisited u xs = u := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [Junction.unvisited,drop_absent (no _ (by simp))]
    exact ih (fun i hi => no i (List.mem_cons.mpr (.inr hi)))

theorem new_on_leg (h : u.length = (Junction.unvisited u (g.legs v)).length + 3) :
    ∃ i ∈ g.legs v, i ∈ u := by
  apply Classical.byContradiction
  intro no
  have eq := remains (u := u) (xs := g.legs v) (fun i hi h' => no ⟨i,hi,h'⟩)
  rw [eq] at h
  omega

theorem needed (du : Junction.distinct u) (t : Junction.Tree g u vs) :
    ∀ w ∈ vs, ∃ i ∈ g.legs w, i ∈ u := by
  induction t with
  | done => simp
  | @grow v u vs _ _ le _ ih =>
    intro w hw
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst w
      exact new_on_leg le
    | inr mem =>
      obtain ⟨distinct,cov,_⟩ := Junction.removal (l := g.legs v) du
      obtain ⟨i,hi,mark⟩ := ih distinct w mem
      exact ⟨i,hi,((cov _).mp mark).1⟩

theorem no_repeat (du : Junction.distinct u) (t : Junction.Tree g u vs) : Junction.distinct vs := by
  induction t with
  | done => trivial
  | @grow v u vs _ _ _ rest ih =>
    obtain ⟨distinct,cov,_⟩ := Junction.removal (l := g.legs v) du
    refine ⟨?_,ih distinct⟩
    intro mem
    obtain ⟨i,hi,atV⟩ := needed distinct rest v mem
    exact ((cov _).mp atV).2 hi

-- 只记录挑了哪边作父臂。一个单元都不能任意添加或删掉。
inductive Wires (chart : Nat → Router) (D : Nat) : List Nat → Net → Prop
  | nil : Wires chart D [] []
  | step {s : Net} {vs : List Nat} (v : Nat) (d : Side) (rest : Wires chart D vs s) :
      Wires chart D (v::vs) ((chart v).chain D d ++ s)

def Live (bank : Nat → Net) (u : Junction.Tubes) (s : Net) :=
  ∀ P, Closed s P → (∀ j, j ∈ u → Closed (bank j) P) →
    (∀ j, j ∉ u → All P (bank j)) → All P s ∧ ∀ j, All P (bank j)

-- 对每个剩余交口只看四个格坐标端面、管号以及采用哪一种已实现的端头。
def PortMap (g : Junction.Net) (chart : Nat → Router) (D : Nat) (bank : Nat → Net)
    (u : Junction.Tubes) (vs : List Nat) :=
  ∀ v ∈ vs, (chart v).Installed D bank u ∧
    (∀ j, j ∈ g.legs v ↔ j ∈ (chart v).port.ids) ∧ (chart v).port.toll = g.weight v

theorem choose (du : Junction.distinct u) (tree : Junction.Tree g u vs)
    (ports : PortMap g chart D bank u vs) (depth : 0 < D) :
    ∃ s, Wires chart D vs s ∧ Live bank u s := by
  induction tree with
  | done => exact ⟨[],.nil,fun P _ _ lit => ⟨all_nil _,fun j => lit j (by simp)⟩⟩
  | @grow v u vs _ old _ _ ih =>
    obtain ⟨y,hy,early⟩ := old
    obtain ⟨ins,which,_⟩ := ports v (by simp)
    obtain ⟨d,id⟩ := num_iff.mp ((which _).mp hy)
    obtain ⟨dis,cov,_⟩ := Junction.removal (l := g.legs v) du
    have smaller : PortMap g chart D bank (Junction.unvisited u (g.legs v)) vs := by
      intro w mem
      obtain ⟨h,eq,fee⟩ := ports w (List.mem_cons.mpr (.inr mem))
      exact ⟨⟨h.1,h.2.1,fun f hf => h.2.2 _ ((cov _).mp hf).1⟩,eq,fee⟩
    obtain ⟨s,draw,live⟩ := ih dis smaller
    refine ⟨_,.step v d draw,?_⟩
    intro P cl all lit
    have h := closed_cat.mp cl
    have parent : All P (bank (num (chart v).port d)) := by rw [id]; exact lit y early
    obtain ⟨wire,new⟩ := Router.spread ins depth h.1 all parent
    have left : ∀ j, j ∉ Junction.unvisited u (g.legs v) → All P (bank j) := by
      intro j no
      by_cases already : j ∈ u
      · have arm : j ∈ g.legs v := Classical.byContradiction
          (fun bad => no ((cov j).mpr ⟨already,bad⟩))
        exact new j already ((which _).mp arm)
      · exact lit j already
    obtain ⟨finish,done⟩ := live P h.2 (fun j hj => all _ ((cov _).mp hj).1) left
    exact ⟨all_cat.mpr ⟨wire,finish⟩,done⟩

theorem Wires.totals (w : Wires chart D vs s)
    (ports : PortMap g chart D bank u vs) (depth : 0 < D) :
    total Unit.boxes s = 0 ∧
    total Unit.dots s = (16*D-9)*vs.length + Junction.toll g vs := by
  induction w with
  | nil => simp [total,Junction.toll]
  | @step s vs v d _ ih =>
    obtain ⟨ins,_,fee⟩ := ports v (by simp)
    obtain ⟨b,c⟩ := (Router.counts ins.1 depth d)
    obtain ⟨z,f⟩ := ih (fun j hj => ports j (List.mem_cons.mpr (.inr hj)))
    rw [total_cat,total_cat,b,c,z,f,fee,List.length_cons,Nat.mul_succ,Junction.toll]
    omega

theorem Wires.inside (w : Wires chart D vs s)
    (valid : ∀ v ∈ vs, (chart v).valid) (depth : 0 < D)
    {p : Cell} (h : Has s p) : ∃ v ∈ vs, (chart v).zone D p := by
  induction w with
  | nil => simp [Has] at h
  | @step s vs v d _ ih =>
    cases has_cat.mp h with
    | inl q => exact ⟨v,by simp,Router.in_zone (valid _ (by simp)) depth q⟩
    | inr q =>
      obtain ⟨j,hj,z⟩ := ih (fun k hk => valid k (List.mem_cons.mpr (.inr hk))) q
      exact ⟨j,List.mem_cons.mpr (.inr hj),z⟩

def Separated (chart : Nat → Router) (D : Nat) (vs : List Nat) :=
  ∀ v ∈ vs, ∀ w ∈ vs, v ≠ w → ∀ p, (chart v).zone D p → ¬ (chart w).zone D p

theorem Wires.packed (w : Wires chart D vs s) (dist : Junction.distinct vs)
    (valid : ∀ v ∈ vs, (chart v).valid) (depth : 0 < D)
    (sep : Separated chart D vs) : Units.Packed s := by
  induction w with
  | nil => trivial
  | @step s vs v d rest ih =>
    obtain ⟨fresh,tail⟩ := dist
    have old : ∀ j ∈ vs, (chart j).valid :=
      fun k hk => valid k (List.mem_cons.mpr (.inr hk))
    have safe : Separated chart D vs :=
      fun i hi j hj => sep i (List.mem_cons.mpr (.inr hi)) j (List.mem_cons.mpr (.inr hj))
    have current := valid v (by simp)
    refine pack_cat.mpr ⟨Cross.packed (Router.radial current depth d),ih tail old safe,?_⟩
    intro p hp hq
    obtain ⟨j,hj,z⟩ := rest.inside old depth hq
    have ne : v ≠ j := fun e => fresh (e.symm ▸ hj)
    exact sep v (by simp) j (List.mem_cons.mpr (.inr hj)) ne p (Router.in_zone current depth hp) z

theorem box_total {m : Mark} (h : Unit.box m ∈ s) : 0 < total Unit.boxes s := by
  induction s with
  | nil => simp at h
  | cons u s ih =>
    rcases List.mem_cons.mp h with rfl | h
    · change 0 < 1 + total Unit.boxes s
      omega
    · have tail := ih h
      rw [total]
      omega

-- 其余材料由若干管和根部激活网组成。尺寸、接面、互斥都在几何坐标上判断。
structure Setup (g : Junction.Net) (chart : Nat → Router) (D : Nat) (bank : Nat → Net)
    (u : Junction.Tubes) (vs : List Nat) (base : Net) (n : Nat) : Prop where
  distinct : Junction.distinct u
  depth : 0 < D
  ports : PortMap g chart D bank u vs
  separate : Separated chart D vs
  usable : ∀ v ∈ vs, ∀ p, (chart v).zone D p → On n p ∧ ¬ Has base p
  support : ∀ j ∈ u, ∀ x ∈ bank j, x ∈ base
  baseIn : ∀ p, Has base p → On n p
  basePack : Units.Packed base

-- 种子版本将在角格根块、双端外根的具体构件中分别推出。
def Seed (bank : Nat → Net) (u : Junction.Tubes) (base : Net) (r : Cell) :=
  ∀ P, Closed base P → P r →
    (∀ j, j ∉ u → All P (bank j)) ∧ ((∀ j, All P (bank j)) → All P base)

theorem build {base : Net} {n : Nat} {r : Cell}
    (tree : Junction.Tree g u vs) (ok : Setup g chart D bank u vs base n)
    (seed : Seed bank u base r) :
    ∃ s, Wires chart D vs s ∧ Units.Packed (base ++ s) ∧
      (∀ p, Has (base ++ s) p → On n p) ∧ Reach (base ++ s) r ∧
      total Unit.boxes s = 0 ∧
      total Unit.dots s = (16*D-9)*vs.length + Junction.toll g vs := by
  obtain ⟨s,wire,live⟩ := choose ok.distinct tree ok.ports ok.depth
  have valid : ∀ v ∈ vs, (chart v).valid := fun v hv => (ok.ports _ hv).1.1
  have zone (p : Cell) (hp : Has s p) : On n p ∧ ¬ Has base p := by
    obtain ⟨v,hv,loc⟩ := wire.inside valid ok.depth hp
    exact ok.usable v hv p loc
  refine ⟨s,wire,pack_cat.mpr ⟨ok.basePack,wire.packed (no_repeat ok.distinct tree)
    valid ok.depth ok.separate,fun p h k => (zone p k).2 h⟩,?_,?_,wire.totals ok.ports ok.depth⟩
  · intro p h
    exact (has_cat.mp h).elim (ok.baseIn p) (fun k => (zone _ k).1)
  · intro P cl start
    obtain ⟨baseCl,wireCl⟩ := closed_cat.mp cl
    obtain ⟨begin,done⟩ := seed P baseCl start
    obtain ⟨w,b⟩ := live P wireCl (fun j hj x hx => baseCl x (ok.support j hj _ hx)) begin
    exact all_cat.mpr ⟨done b,w⟩

#print axioms no_repeat
#print axioms choose
#print axioms Wires.packed
#print axioms build

-- MARKER
end Upper.Network
