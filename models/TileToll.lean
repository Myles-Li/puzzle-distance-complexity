-- SPDX-License-Identifier: MIT
-- 根部两侧都被使用，并从不应进入的一侧继续走时，包围盒下界至少增一。
-- 若还碰到正横轴的远端，则再增一。用单列压缩或绕横轴分区的反射实现精确增量。
import TileShrink
namespace TileNet.Plateau
open Physical TileCharge
variable {s : List Cell} {a b : Int}

def Toll (s : List Cell) (Y : Int) :=
  (∀ p, p∈s → p.1+Y+2≤(s.length:Int)) ∧
    ∀ X : Int, 2≤X → (X,0)∈s → X+Y+3≤(s.length:Int)

def pinch (x : Int) := if x≤0 then x else x-1
def col (p : Cell) := (pinch p.1,p.2)
def row (p : Cell) := (p.1,pinch p.2)

theorem col_short : Short s col := by
  intro p _ q _ e
  simp only [col,pinch,Prod.mk.injEq,Adj] at *
  split <;> split <;> omega

theorem row_short : Short s row := by
  intro p _ q _ e
  simp only [row,pinch,Prod.mk.injEq,Adj] at *
  split <;> split <;> omega

theorem box_bound {p q : Cell} (h : Junction.Connected s)
    (z : (0,0)∈s) (hp : p∈s) (hq : q∈s) : p.1+q.2+1≤(s.length:Int) := by
  obtain ⟨r,inside,cost⟩ := h.bbox
  have x := inside _ hp
  have y := inside _ hq
  have w := inside _ z
  simp only [Junction.Box.inside,Junction.Box.span] at x y w cost
  omega

theorem square (h : Junction.Connected s) (z : (0,0)∈s)
    (l : (1,0)∈s) (v : (0,1)∈s) (c : (1,1)∈s)
    (deep : (a,b)∈s) (ax : 2≤a) (by' : 2≤b) : Toll s b := by
  obtain ⟨r,conn,size,mem⟩ := shrink h col_short z v l c (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl
  have zero : (0,0)∈r := mem _ z
  have below : (0,1)∈r := mem _ v
  have far : (a-1,b)∈r := by simpa only [col,pinch,if_neg (show ¬ a≤0 by omega)] using mem _ deep
  constructor
  · intro p hp
    have paid := box_bound conn zero (mem _ hp) far
    simp only [col,pinch] at paid
    split at paid <;> omega
  intro X pos hit
  have right : (X-1,0)∈r := by simpa only [col,pinch,if_neg (show ¬ X≤0 by omega)] using mem _ hit
  have cost := four_sectors (X:=X-1) (Y:=b) conn zero right below far
    (by omega) (by decide) (by omega) (by omega) (.inl (Int.le_refl _)) (.inr (Int.le_refl _))
  omega

theorem vertical (h : Junction.Connected s) (z : (0,0)∈s)
    (v : (0,1)∈s) (t : (0,2)∈s) {x : Int} (nz : x≠0)
    (lo : (x,0)∈s) (hi : (x,1)∈s)
    (deep : (a,b)∈s) (ax : 2≤a) (by' : 2≤b) : Toll s b := by
  obtain ⟨r,conn,size,mem⟩ := shrink h row_short z lo v hi (by simp [Ne.symm nz])
    (by decide) (by simp) (by simp) (by simp) rfl rfl
  have zero : (0,0)∈r := mem _ z
  have below : (0,1)∈r := mem _ t
  have far : (a,b-1)∈r := by simpa only [row,pinch,if_neg (show ¬ b≤0 by omega)] using mem _ deep
  constructor
  · intro p hp
    have paid := box_bound conn zero (mem _ hp) far
    simp only [row] at paid
    omega
  intro X pos hit
  have right : (X,0)∈r := mem _ hit
  have cost := four_sectors (X:=X) (Y:=b-1) conn zero right below far
    (by omega) (by decide) (by omega) (by omega) (.inl (Int.le_refl _)) (.inr (Int.le_refl _))
  omega

def foldAt (p : Cell) := (if p.2≤0 then -p.1 else p.1,p.2)

theorem fold_short (cut : ¬∃ x : Int, x≠0 ∧ (x,0)∈s ∧ (x,1)∈s) :
    Short s foldAt := by
  have cross {p q : Cell} (hp : p∈s) (hq : q∈s) (e : Adj p q) (a : p.2≤0) (b : ¬ q.2≤0) :
      p.1=0 ∧ q.1=0 := by
    unfold Adj at e
    have low : (p.1,0)∈s := (show p=(p.1,0) from Prod.ext rfl (by omega)) ▸ hp
    have high : (p.1,1)∈s := (show q=(p.1,1) from Prod.ext (by omega) (by omega)) ▸ hq
    have zero : p.1=0 := Classical.byContradiction fun nz => cut ⟨_,nz,low,high⟩
    omega
  intro p hp q hq e
  right
  have x := cross hp hq e
  have y := cross hq hp (Junction.Adj.symm e)
  simp only [foldAt,Adj] at e ⊢
  split <;> split <;> omega

theorem reflected (h : Junction.Connected s) (z : (0,0)∈s)
    (l : (1,0)∈s) (cut : ¬∃ x : Int, x≠0 ∧ (x,0)∈s ∧ (x,1)∈s)
    (deep : (a,b)∈s) (ax : 2≤a) (by' : 2≤b) : Toll s b := by
  have conn : Junction.Connected (s.map foldAt) :=
    transport h (fold_short cut) (fun p hp => List.mem_map.mpr ⟨p,hp,rfl⟩) (fun _ m => List.mem_map.mp m)
  obtain ⟨r,inside,cost⟩ := conn.bbox
  have see (p : Cell) (hp : p∈s) := inside _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
  have zero := see _ z
  have right := see _ l
  have endp := see _ deep
  simp only [Junction.Box.inside,Junction.Box.span,List.length_map,foldAt,if_pos (Int.le_refl 0),
    if_neg (show ¬b≤0 by omega)] at zero right endp cost
  constructor
  · intro p hp
    have t := see _ hp
    simp only [Junction.Box.inside,foldAt] at t
    split at t <;> omega
  intro X _ hit
  have t := see _ hit
  simp only [Junction.Box.inside,foldAt,if_pos (Int.le_refl 0)] at t
  omega

def Wide (s : List Cell) := (1,0)∈s ∧ (0,1)∈s ∧ ((1,1)∈s ∨ (0,2)∈s)

theorem toll (h : Junction.Connected s) (z : (0,0)∈s) (w : Wide s)
    (deep : (a,b)∈s) (ax : 2≤a) (by' : 2≤b) : Toll s b := by
  obtain ⟨l,v,c|t⟩ := w
  · exact square h z l v c deep ax by'
  by_cases ex : ∃ x : Int, x≠0 ∧ (x,0)∈s ∧ (x,1)∈s
  · obtain ⟨_,nz,lo,hi⟩ := ex
    exact vertical h z v t nz lo hi deep ax by'
  exact reflected h z l ex deep ax by'

#print axioms toll
end TileNet.Plateau

