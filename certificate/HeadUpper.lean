-- SPDX-License-Identifier: MIT
-- 对称端头的两种实走上界。U 在孤端直接启动 N，另一端通过 H,G,F,B 与两星格启动 U。
import RootFork

namespace Upper.Corner
open TileCharge Physical Units

def Lit (P : Cell → Prop) (m : Mark) := ∀ i, i ∈ m.labels → P i

theorem lit_by {P : Cell → Prop} {s : Net} {m : Mark} (cl : Closed s P)
    (mem : Unit.box m ∈ s) (p : Open P m.g) : Lit P m := cl _ mem p

theorem lit_part {P : Cell → Prop} {m : Mark} {p : Cell} (h : Lit P m)
    (hp : Pipe.Pad m.lo p) : P p := h _ ((Pipe.labels m p).mpr hp)

theorem loc_in (e : Int) (i : Bool) {x y a b : Int}
    (h : x ≤ a ∧ a ≤ x+1 ∧ y ≤ b ∧ b ≤ y+1) :
    Pipe.Pad (loc e i x y) (loc e i a b) := by
  cases i <;> simp [Pipe.Pad,loc,coord] <;> omega

theorem loc_adj (e : Int) (i : Bool) {x y a b : Int} (h : Adj (x,y) (a,b)) :
    Adj (loc e i x y) (loc e i a b) := by
  cases i <;> simp [Adj,loc,coord] at * <;> omega

variable {e : Int} {i b : Bool} {P : Cell → Prop}

theorem leaf_chain (cl : Closed (shell e i) P) (seed : P (loc e i 2 3)) :
    Lit P (H e i) ∧ Lit P (G e i) ∧ Lit P (F e i) ∧ Lit P (B e i) := by
  have mH : Unit.box (H e i) ∈ shell e i := by simp [shell,capMarks,leaves]
  have mG : Unit.box (G e i) ∈ shell e i := by simp [shell,capMarks,leaves]
  have mF : Unit.box (F e i) ∈ shell e i := by simp [shell,capMarks,leaves]
  have mB : Unit.box (B e i) ∈ shell e i := by simp [shell,capMarks,leaves]
  have h := lit_by cl mH (open_by seed (by
    rw [H,stamp_gate]
    apply loc_adj
    simp [Adj,bit]))
  have inH : P (loc e i 2 4) := lit_part h (by rw [H,stamp_lo]; apply loc_in; decide)
  have g := lit_by cl mG (open_by inH (by
    rw [G,stamp_gate]
    apply loc_adj
    simp [Adj,bit]))
  have inG : P (loc e i 0 4) := lit_part g (by rw [G,stamp_lo]; apply loc_in; decide)
  have f := lit_by cl mF (open_by inG (by
    rw [F,stamp_gate]
    apply loc_adj
    simp [Adj,bit]))
  have inF : P (loc e i (-1) 4) := lit_part f (by rw [F,stamp_lo]; apply loc_in; decide)
  have lit := lit_by cl mB (open_by inF (by
    rw [B,stamp_gate]
    apply loc_adj
    simp [Adj,bit]))
  exact ⟨h,g,f,lit⟩

theorem fill (u : Lit P (U e i))
    (leaves : Lit P (H e i) ∧ Lit P (G e i) ∧ Lit P (F e i) ∧ Lit P (B e i)) :
    All P (shell e i) :=
  all_cons.mpr ⟨u,all_cons.mpr ⟨leaves.1,all_cons.mpr ⟨leaves.2.1,
    all_cons.mpr ⟨leaves.2.2.1,all_cons.mpr ⟨leaves.2.2.2,all_nil _⟩⟩⟩⟩⟩

theorem close_entry (cl : Closed (surround e i false) P) (p : Open P (U e i).g) :
    Open P (N e i).g ∧ (P (loc e i 2 3) → All P (surround e i false)) := by
  have shellCl := (closed_cat.mp cl).1
  have u := lit_by shellCl (m := U e i) (by simp [shell,capMarks]) p
  have prev : P (loc e i 1 1) := lit_part u (by rw [U,stamp_lo]; apply loc_in; decide)
  refine ⟨open_by prev ?_,fun seed => all_cat.mpr ⟨fill u (leaf_chain shellCl seed),all_nil _⟩⟩
  rw [N,stamp_gate]
  apply loc_adj
  simp [Adj,bit]

theorem far_entry (cl : Closed (surround e i true) P) (seed : P (loc e i 2 3)) :
    All P (surround e i true) := by
  obtain ⟨shellCl,rest⟩ := closed_cat.mp cl
  have leaves := leaf_chain shellCl seed
  have prev : P (loc e i (-1) 2) := lit_part leaves.2.2.2 (by rw [B,stamp_lo]; apply loc_in; decide)
  have middle := dot_open rest (x := loc e i (-1) 1) (by simp [extras,stars])
    (open_by prev (by apply loc_adj; simp [Adj]))
  have last := dot_open rest (x := loc e i (-1) 0) (by simp [extras,stars])
    (open_by middle (by apply loc_adj; simp [Adj]))
  have u := lit_by shellCl (m := U e i) (by simp [shell,capMarks]) (open_by last (by
    rw [U,stamp_gate]
    apply loc_adj
    simp [Adj,bit]))
  exact all_cat.mpr ⟨fill u leaves,all_cons.mpr ⟨all_dot middle,
    all_cons.mpr ⟨all_dot last,all_nil _⟩⟩⟩

-- 管身左端宏格对应的虚拟原点。若 i 为真，整个管身作对角镜像。
def endBlock (e : Int) : Cell := (e+2,0)

theorem head_mark (e : Int) (i : Bool) :
    flipMark i (Pipe.Side.wall (endBlock e) .west).m = N e i := rfl

theorem head_gate (e : Int) (i : Bool) :
    flip i (Pipe.Side.cap (endBlock e) .west) = (N e i).g := by
  rw [← head_mark,flip_gate,Pipe.Side.cap_gate]

theorem seed_in {a : Pipe.Mosaic} {s : List Pipe.Hop} (w : a.Wound s)
    (cover : ∀ p, Pipe.Big (endBlock e) p → a.Occ p) (i : Bool) :
    Has (mirror i (Pipe.net s)) (loc e i 2 3) := by
  change Has _ (flip i (e+2,3))
  rw [flip_in,w.cover]
  exact cover _ (by simp [Pipe.Big,endBlock]; omega)

def branch (e : Int) (i remote : Bool) (s : List Pipe.Hop) :=
  mirror i (Pipe.net s) ++ surround e i remote

theorem head_start {a : Pipe.Mosaic} {s : List Pipe.Hop} (w : a.Wound s)
    (cover : ∀ p, Pipe.Big (endBlock e) p → a.Occ p) (west : a.Free (endBlock e) .west)
    (cl : Closed (branch e i false s) P) (p : Open P (U e i).g) :
    All P (branch e i false s) := by
  obtain ⟨main,extra⟩ := closed_cat.mp cl
  obtain ⟨entry,done⟩ := close_entry extra p
  have tube := mirrored_entry w west main (by rwa [head_gate])
  exact all_cat.mpr ⟨tube,done (tube _ (seed_in w cover _))⟩

theorem tail_start {a : Pipe.Mosaic} {s : List Pipe.Hop} (w : a.Wound s)
    (cover : ∀ p, Pipe.Big (endBlock e) p → a.Occ p) {p : Cell} {d : Pipe.Side}
    (free : a.Free p d) (cl : Closed (branch e i true s) P)
    (entry : Open P (flip i (Pipe.Side.cap p d))) :
    All P (branch e i true s) := by
  obtain ⟨main,extra⟩ := closed_cat.mp cl
  have tube := mirrored_entry w free main entry
  exact all_cat.mpr ⟨tube,far_entry extra (tube _ (seed_in w cover _))⟩

theorem branch_count {a : Pipe.Mosaic} {s : List Pipe.Hop} (w : a.Wound s)
    (e : Int) (i b : Bool) :
    total Unit.boxes (branch e i b s) = a.count + 5 ∧
    total Unit.dots (branch e i b s) = if b then 2 else 0 := by
  rw [branch,total_cat,total_cat,(flip_counts _ _).1,(flip_counts _ _).2,w.count.1,w.count.2]
  cases b <;> exact ⟨rfl,rfl⟩

#print axioms close_entry
#print axioms far_entry
#print axioms head_start
#print axioms tail_start
#print axioms branch_count

end Upper.Corner
