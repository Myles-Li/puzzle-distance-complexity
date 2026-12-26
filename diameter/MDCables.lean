-- SPDX-License-Identifier: MIT
-- 将每个方块内的段按原线顺序合并，保留所有交叉口标记。
import MDFlowPath
namespace MDGrid
open MDScene DirectedTRVB Rail
variable {T C : Type} [DecidableEq T] [DecidableEq C] (N : MDFlow.Net T C)

def path : List (Rail T C) → Rope (Crossing N) → Rope (Crossing N)
  | [],r => r
  | a::l,r => (lay N a).join (path l r)

def strip (e : Pin T C) := gather (fun a => (lay N a).cells) (course N e)

theorem path_cells (l : List (Rail T C)) (r : Rope (Crossing N)) :
    (path N l r).cells = gather (fun a => (lay N a).cells) l ++ r.cells := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [path,Rope.join_cells,gather,ih,List.append_assoc]

theorem path_marks (l : List (Rail T C)) (r : Rope (Crossing N)) :
    (path N l r).marks = gather (fun a => (lay N a).marks) l ++ r.marks := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [path,Rope.join_marks,gather,ih,List.append_assoc]

theorem path_stop (l : List (Rail T C)) (r : Rope (Crossing N)) :
    (path N l r).stop = r.stop := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [path,Rope.join_stop,ih]

theorem connects {l : List (Rail T C)} {p : Spot} {r : Rope (Crossing N)}
    (k : Rope.Linked (xport N) r) (flow : Flow N p l r.start) :
    adj p (path N l r).start ∧ Rope.Linked (xport N) (path N l r) := by
  induction l generalizing p with
  | nil => exact ⟨flow,k⟩
  | cons a l ih =>
    obtain ⟨m,t⟩ := ih flow.2
    rw [path,Rope.join_start,(Rail.ends N a).1]
    exact ⟨flow.1,(lay_linked N a).join t (by rw [(Rail.ends N a).2]; exact m)⟩

def arm (i : Pin T C) (b : Bool) : Part := ⟨nose N i b,stem N i b,(xpos N i b,31)⟩
def cable (e : Pin T C) : Rope (Crossing N) :=
  (Rope.done (arm N e true)).join
    (path N (course N e) (.done (arm N (N.wire e) false).rev))

theorem cable_start (e : Pin T C) : (cable N e).start = nose N e true := by
  rw [cable,Rope.join_start]; rfl

theorem cable_stop (e : Pin T C) : (cable N e).stop = nose N (N.wire e) false := by
  rw [cable,Rope.join_stop,path_stop]; rfl

theorem cable_linked (e : Pin T C) : Rope.Linked (xport N) (cable N e) := by
  let t := Rope.done (X:=Crossing N) (arm N (N.wire e) false).rev
  have k : Rope.Linked (xport N) t := Part.valid_rev (a:=arm N (N.wire e) false)
    (branch_chain N _ _)
  obtain ⟨edge,linked⟩ := connects N k (route N e)
  exact Rope.Linked.join (a:=.done (arm N e true)) (branch_chain N e true) linked edge

theorem cable_cells (e : Pin T C) :
    (cable N e).cells = branch N e true ++
      (strip N e ++ (branch N (N.wire e) false).reverse) := by
  rw [cable,Rope.join_cells,path_cells,Rope.cells,Rope.cells,Part.cells_rev]
  rfl

theorem cable_cover (z : Crossing N × Bool) : z ∈ (cable N (source N z)).marks := by
  obtain ⟨x,b⟩ := z
  rw [cable,Rope.join_marks,path_marks]
  apply mem_cat.mpr
  right
  exact mem_cat.mpr (.inl (mem_gather.mpr ⟨seat N x b,(in_course N).mpr
    ⟨seat_owner N x b,seat_legal N x b⟩,lay_seat N _ _⟩))

variable {e f : Pin T C} {v : Spot}

theorem strip_mem : v ∈ strip N e ↔
    ∃ a : Rail T C, a.owner=e ∧ Legal N a ∧ v ∈ (lay N a).cells := by
  rw [strip,mem_gather]
  constructor
  · rintro ⟨a,m,t⟩
    obtain ⟨q,k⟩ := (in_course N).mp m
    exact ⟨a,q,k,t⟩
  rintro ⟨a,q,k,t⟩
  exact ⟨a,(in_course N).mpr ⟨q,k⟩,t⟩

theorem strip_fit (m : v ∈ strip N e) : below (side N) v := by
  obtain ⟨_,_,k,t⟩ := (strip_mem N).mp m
  exact lay_fit N k t

theorem strip_only (a : v ∈ strip N e) (b : v ∈ strip N f) : e=f := by
  obtain ⟨i,rfl,h,m⟩ := (strip_mem N).mp a
  obtain ⟨j,rfl,k,t⟩ := (strip_mem N).mp b
  exact congrArg Rail.owner (lay_only N h k m t)

theorem strip_fresh (e : Pin T C) : Fresh (strip N e) := by
  have aux (l : List (Rail T C)) (f : Apart l) (k : ∀ x ∈ l, Legal N x) :
      Fresh (gather (fun a => (lay N a).cells) l) := by
    induction l with
    | nil => trivial
    | cons x l ih =>
      have use (y) (m : y ∈ l) := k y (List.mem_cons_of_mem _ m)
      refine fresh_cat.mpr ⟨lay_fresh N x,ih f.2 use,?_⟩
      intro v m n
      obtain ⟨y,ym,t⟩ := mem_gather.mp n
      have eq := lay_only N (k x (by simp)) (use y ym) m t
      exact f.1 (eq.symm ▸ ym)
  exact aux _ (course_clean N e) (fun _ m => ((in_course N).mp m).2)

end MDGrid

