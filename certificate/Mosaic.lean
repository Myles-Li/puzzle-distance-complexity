-- SPDX-License-Identifier: MIT
-- 从任意不重叠的大格拼接树和尚未使用的共面，构造单圈和可从端面激活的整管。
import Macro

namespace Upper.Pipe
open TileCharge Units Side

-- 缩半砖只用于开关。窄端有上下两个微块，各自仍为 2×2。
inductive Shape where
  | full
  | thin
  | flat

def Shape.edges (p : Cell) : Shape → List Hop
  | .full => macro4 p
  | .thin => [wall (p.1-2,p.2) east,wall p west]
  | .flat => [wall p north,wall (p.1,p.2-2) south]

theorem Shape.loop (p : Cell) (s : Shape) : Loop (s.edges p) := by
  rcases p with ⟨x,y⟩
  cases s with
  | full => exact macro_loop _
  | thin =>
    let a := wall (x-2,y) east
    let b := wall (x,y) west
    have e : a.dst = b.src := by simp [a,b,wall,tile,Hop.dst]
    have f : b.dst = a.src := by simp [a,b,wall,tile,Hop.dst]
    refine ⟨a.src,Track.step (ok _ _) ?_⟩
    change Track a.dst [b] a.src
    rw [e,← f]
    exact .step (ok _ _) .nil
  | flat =>
    let a := wall (x,y) north
    let b := wall (x,y-2) south
    have e : a.dst = b.src := by simp [a,b,wall,tile,Hop.dst]
    have f : b.dst = a.src := by simp [a,b,wall,tile,Hop.dst]
    refine ⟨a.src,Track.step (ok _ _) ?_⟩
    change Track a.dst [b] a.src
    rw [e,← f]
    exact .step (ok _ _) .nil

theorem Shape.packed (p : Cell) (s : Shape) : Packed (net (s.edges p)) := by
  cases s with
  | full => exact macro_packed _
  | thin | flat =>
    simp [edges,net,Packed,Has,box_pad,Pad,wall,tile]
    intro i
    omega

def Shape.w : Shape → Int | .thin => 2 | _ => 4
def Shape.h : Shape → Int | .flat => 2 | _ => 4

def Shape.occupies (p : Cell) (s : Shape) (i : Cell) :=
  p.1 ≤ i.1 ∧ i.1 < p.1+s.w ∧ p.2 ≤ i.2 ∧ i.2 < p.2+s.h

theorem Shape.cover (p : Cell) (s : Shape) (i : Cell) :
    Has (net (s.edges p)) i ↔ s.occupies p i := by
  cases s with
  | full =>
    rw [edges,macro_has]
    simp [occupies,Big,w,h]
    omega
  | thin | flat =>
    simp [edges,net,Has,box_pad,Pad,wall,tile,occupies,w,h]
    omega

inductive Mosaic where
  | brick (p : Cell) (s : Shape)
  | glue (left right : Mosaic) (p q : Cell) (d : Side)

namespace Mosaic
def grid (p : Cell) := brick p .full

def raw : Mosaic → Net
  | .brick p s => net (s.edges p)
  | .glue l r _ _ _ => l.raw ++ r.raw

def Occ : Mosaic → Cell → Prop
  | .brick p s,i => s.occupies p i
  | .glue l r _ _ _,i => l.Occ i ∨ r.Occ i

-- 同一面不得重复拼接。所有条件都在原来的大格集合上判断。
def Free : Mosaic → Cell → Side → Prop
  | .brick p s,x,f => wall x f ∈ s.edges p
  | .glue l r p q d,x,f =>
    (l.Free x f ∧ (x ≠ p ∨ f ≠ d)) ∨ (r.Free x f ∧ (x ≠ q ∨ f ≠ d.opp))

def Legal : Mosaic → Prop
  | .brick _ _ => True
  | .glue l r p q d => l.Legal ∧ r.Legal ∧ l.Free p d ∧ r.Free q d.opp ∧ Side.Fits p q d ∧
      ∀ i, l.Occ i → ¬ r.Occ i

def count : Mosaic → Nat
  | .brick _ .full => 4
  | .brick _ .thin => 2
  | .brick _ .flat => 2
  | .glue l r _ _ _ => l.count + r.count

theorem grid_free (p : Cell) (d : Side) : (grid p).Free p d := macro_walls _ _

theorem cover (a : Mosaic) (i : Cell) : Has a.raw i ↔ a.Occ i := by
  induction a with
  | brick p s => exact s.cover _ _
  | glue l r p q d ia ib => rw [raw,has_cat,ia,ib,Occ]

theorem grid_occ (p : Cell) (i : Cell) : (grid p).Occ i ↔ Big p i := by
  simp [grid,Occ,Shape.occupies,Shape.w,Shape.h,Big]
  omega

theorem totals (a : Mosaic) :
    total Unit.boxes a.raw = a.count ∧ total Unit.dots a.raw = 0 := by
  induction a with
  | brick p s => cases s <;> exact ⟨rfl,rfl⟩
  | glue l r p q d ia ib => rw [raw,count,total_cat,total_cat,ia.1,ib.1,ia.2,ib.2]; exact ⟨rfl,rfl⟩

theorem packed {a : Mosaic} (h : a.Legal) : Packed a.raw := by
  induction a with
  | brick p s => exact s.packed _
  | glue l r p q d ia ib =>
    obtain ⟨hl,hr,_,_,_,sep⟩ := h
    exact pack_cat.mpr ⟨ia hl,ib hr,fun i hi g => sep i ((l.cover _).mp hi) ((r.cover _).mp g)⟩

theorem exists_loop {a : Mosaic} (h : a.Legal) :
    ∃ s, Loop s ∧ SameSpace a.raw (net s) ∧ ∀ p d, a.Free p d → wall p d ∈ s := by
  induction a with
  | brick p k => exact ⟨k.edges p,k.loop _,SameSpace.refl _,fun _ _ e => e⟩
  | glue l r p q d ia ib =>
    obtain ⟨hl,hr,lp,rq,fit,_⟩ := h
    obtain ⟨s,sl,space,doors⟩ := ia hl
    obtain ⟨t,tl,place,caps⟩ := ib hr
    obtain ⟨u,loop,same,old,new⟩ := weld fit sl tl (doors _ _ lp) (caps _ _ rq)
    refine ⟨u,loop,(space.cat place).trans same,?_⟩
    intro x f hf
    rcases hf with ⟨h,k⟩ | ⟨h,k⟩
    · apply old _ (doors _ _ h)
      intro eq
      obtain ⟨i,j⟩ := wall_inj eq
      exact k.elim (fun no => no i) (fun no => no j)
    · apply new _ (caps _ _ h)
      intro eq
      obtain ⟨i,j⟩ := wall_inj eq
      exact k.elim (fun no => no i) (fun no => no j)

-- 对所有尚空闲端面共用一个固定材料集合和门安排，激活端可以任意选择。
theorem port_net {a : Mosaic} (h : a.Legal) :
    ∃ s : Net, Packed s ∧ total Unit.boxes s = a.count ∧ total Unit.dots s = 0 ∧
      (∀ i, Has s i ↔ a.Occ i) ∧
      (∀ p d, a.Free p d → Unit.box (wall p d).m ∈ s ∧
        ∀ P, Closed s P → Open P (cap p d) → All P s) := by
  obtain ⟨hs,loop,space,doors⟩ := exists_loop h
  refine ⟨net hs,space.pack.mp (packed h),space.boxes.symm.trans a.totals.1,
    space.dots.symm.trans a.totals.2,fun i => (space.same i).symm.trans (a.cover i),?_⟩
  intro p d f
  exact ⟨List.mem_map.mpr ⟨_,doors _ _ f,rfl⟩,fun _ cl g =>
    loop.fire (doors _ _ f) cl (by rwa [cap_gate])⟩

-- 若某个未拼的面恰进入西北块，就可把门改成其左上角作为根。
theorem root_net {a : Mosaic} (h : a.Legal) {p : Cell} (free : a.Free p west) :
    ∃ s : Net, Packed s ∧ total Unit.boxes s = a.count ∧ total Unit.dots s = 0 ∧
      (∀ i, Has s i ↔ a.Occ i) ∧ Unit.box (tile p false false) ∈ s ∧ Reach s p := by
  obtain ⟨hs,loop,space,doors⟩ := exists_loop h
  obtain ⟨s,same,u,rch,_⟩ := loop.change_root (doors _ _ free) (tile p false false) rfl
  have all := space.trans same
  refine ⟨s,all.pack.mp (packed h),all.boxes.symm.trans a.totals.1,
    all.dots.symm.trans a.totals.2,fun i => (all.same i).symm.trans (a.cover i),u,?_⟩
  simpa [bit] using rch

#print axioms exists_loop
#print axioms port_net
#print axioms root_net
end Mosaic
end Upper.Pipe
