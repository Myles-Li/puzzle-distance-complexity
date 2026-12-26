-- SPDX-License-Identifier: MIT
-- 回放用查找表。仅缓存交叉器的坐标，导出的每条实物线与原布线逐项相等。
import MDFGrid
namespace MDFlow.Export
open MDGrid
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : Net T C)

abbrev Cache := List (Block × Crossing N)
def entries (xs : List (Crossing N)) : Cache N := xs.map (fun x => (block N x,x))

def find (q : Block) : Cache N → Option (Crossing N)
  | [] => none
  | (p,x)::xs => if p=q then some x else find q xs

theorem find_entries (q : Block) (xs : List (Crossing N)) :
    find N q (entries N xs)=findBlock N q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change find N q ((block N x,x)::entries N xs)=_
    rw [find,findBlock,ih]

def lay (tbl : Cache N) (a : Rail T C) : Rope (Crossing N) :=
  match find N (Rail.atBlock N a) tbl with
  | some x => splice (crossMount N x) x a.vertical
  | none => .done (MDGrid.install (Rail.fixing N a) (Rail.plain N a))

def path (tbl : Cache N) : List (Rail T C) → Rope (Crossing N) → Rope (Crossing N)
  | [],r => r
  | a::l,r => (lay N tbl a).join (path tbl l r)

def cable (tbl : Cache N) (e : Pin T C) : Rope (Crossing N) :=
  (Rope.done (arm N e true)).join
    (path N tbl (course N e) (.done (arm N (N.wire e) false).rev))

theorem lay_eq (a : Rail T C) :
    lay N (entries N (crossings N).seq) a=Rail.lay N a := by
  unfold lay Rail.lay MDGrid.lookup
  rw [find_entries]
  cases findBlock N (Rail.atBlock N a) (crossings N).seq <;> rfl

theorem path_eq (l : List (Rail T C)) (r : Rope (Crossing N)) :
    path N (entries N (crossings N).seq) l r=MDGrid.path N l r := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [path,MDGrid.path,lay_eq,ih]

theorem cable_eq (e : Pin T C) :
    cable N (entries N (crossings N).seq) e=MDGrid.cable N e := by
  unfold cable MDGrid.cable
  rw [path_eq]

#print axioms cable_eq
end MDFlow.Export
