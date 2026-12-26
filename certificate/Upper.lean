-- SPDX-License-Identifier: MIT
-- 几何生成树的确定性编译及四格块终态。只用 Lean 4.8 自带的 Init。
import BoardWalk
import Weave

namespace Upper
open TileCharge
open Weave

theorem symm {x y : Cell} (e : Adj x y) : Adj y x := by
  unfold Adj at *
  omega

theorem links (m : Mark) :
    Adj m.g m.b ∧ Adj m.b m.a ∧ Adj m.a m.d ∧ Adj m.d m.g ∧
    m.g ≠ m.b ∧ m.g ≠ m.a ∧ m.g ≠ m.d ∧ m.b ≠ m.a ∧ m.b ≠ m.d ∧ m.a ≠ m.d := by
  rcases m with ⟨⟨x,y⟩,fx,fy,rev⟩
  cases fx <;> cases fy <;> cases rev <;>
    simp [Adj, Mark.g, Mark.b, Mark.a, Mark.d, Mark.u, Mark.v, bit] <;> omega

def tri (m : Mark) : Triple Cell := ⟨m.b, m.a, m.d⟩

theorem mem_cat {α : Type} {i : α} {p q : List α} :
    i ∈ p ++ q ↔ i ∈ p ∨ i ∈ q := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append,List.mem_cons, ih, or_assoc]

-- 材料只有两种。结点只保存静态的连接位置 x，走法由后面的 word 计算。
inductive Tree where
  | dot (c : Cell)
  | box (m : Mark)
  | join (a b : Tree) (x : Cell)

namespace Tree
def root : Tree → Cell
  | .dot c => c
  | .box m => m.g
  | .join a _ _ => a.root

def marks : Tree → List Mark
  | .dot _ => []
  | .box m => [m]
  | .join a b _ => a.marks ++ b.marks

def dots : Tree → List Cell
  | .dot c => [c]
  | .box _ => []
  | .join a b _ => a.dots ++ b.dots

def Has : Tree → Cell → Prop
  | .dot c, i => i = c
  | .box m, i => i ∈ m.labels
  | .join a b _, i => a.Has i ∨ b.Has i

def Sep (a b : Tree) : Prop := ∀ i, a.Has i → b.Has i → False

def Good : Tree → Prop
  | .dot _ => True
  | .box _ => True
  | .join a b x => a.Good ∧ b.Good ∧ a.Has x ∧ Adj x b.root ∧ a.Sep b

theorem root_in (t : Tree) : t.Has t.root := by
  induction t with
  | dot => rfl
  | box => simp [Has, root, Mark.labels]
  | join _ _ _ ih _ => exact .inl ih

theorem has_mark {m : Mark} {t : Tree} (h : m ∈ t.marks)
    {c : Cell} (hc : c ∈ m.labels) : t.Has c := by
  induction t with
  | dot => simp [marks] at h
  | box u =>
    have eq : m = u := by simpa [marks] using h
    subst u
    exact hc
  | join a b x ih ik =>
    rw [marks, mem_cat] at h
    exact h.imp ih ik

theorem has_dot {c : Cell} {t : Tree} (h : c ∈ t.dots) : t.Has c := by
  induction t with
  | dot => simpa [dots, Has] using h
  | box => simp [dots] at h
  | join a b x ih ik =>
    rw [dots, mem_cat] at h
    exact h.imp ih ik

theorem has_iff (t : Tree) (c : Cell) :
    t.Has c ↔ c ∈ t.dots ∨ ∃ m, m ∈ t.marks ∧ c ∈ m.labels := by
  constructor
  · intro h
    induction t with
    | dot => exact .inl (List.mem_cons.mpr (Or.inl h))
    | box m => exact .inr ⟨m, by simp [marks], h⟩
    | join a b x ih ik =>
      rw [dots, marks, mem_cat]
      cases h with
      | inl u =>
        rcases ih u with h | ⟨m,hm,g⟩
        · exact .inl (.inl h)
        · exact .inr ⟨m, mem_cat.mpr (.inl hm),g⟩
      | inr u =>
        rcases ik u with h | ⟨m,hm,g⟩
        · exact .inl (.inr h)
        · exact .inr ⟨m, mem_cat.mpr (.inr hm),g⟩
  · rintro (h | ⟨m,hm,g⟩)
    · exact has_dot h
    · exact has_mark hm g

theorem clear_out {t : Tree} {x : Cell} (out : ¬ t.Has x)
    (u : Triple Cell) (h : u ∈ t.marks.map tri) : clear x u := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  have no : x ∉ m.labels := fun h => out (has_mark hm h)
  simp [Mark.labels] at no
  simp [clear,tri,no]

theorem clear_root {t : Tree} (g : t.Good) :
    ∀ u ∈ t.marks.map tri, clear t.root u := by
  induction t with
  | dot => simp [marks]
  | box m =>
    obtain ⟨_,_,_,_,gb,ga,gd,_⟩ := links m
    simp [root,marks,clear,tri,gb,ga,gd]
  | join a b x ih _ =>
    obtain ⟨ga,_,_,_,sep⟩ := g
    intro u h
    rw [marks,List.map_append,mem_cat] at h
    exact h.elim (ih ga u) (clear_out (sep _ a.root_in) u)

-- 只检查步的终点，加入起点后就是整条轨迹的访问集合。
def Hit (i : Cell) (p : Word Cell) : Prop := ∃ e ∈ p, i = e.2

theorem hit_cons {i : Cell} {e : Step Cell} {p : Word Cell} :
    Hit i (e :: p) ↔ i = e.2 ∨ Hit i p := by
  constructor
  · rintro ⟨d,hd,eq⟩
    cases List.mem_cons.mp hd with
    | inl h => exact .inl (by rwa [← h])
    | inr h => exact .inr ⟨d,h,eq⟩
  · rintro (eq | ⟨d,hd,eq⟩)
    · exact ⟨e,by simp,eq⟩
    · exact ⟨d,List.mem_cons.mpr (.inr hd),eq⟩

theorem hit_cat {i : Cell} {p q : Word Cell} :
    Hit i (p ++ q) ↔ Hit i p ∨ Hit i q := by
  constructor
  · rintro ⟨d,hd,eq⟩
    exact (mem_cat.mp hd).imp (fun h => ⟨d,h,eq⟩) (fun h => ⟨d,h,eq⟩)
  · rintro (⟨d,hd,h⟩ | ⟨d,hd,h⟩)
    · exact ⟨d,mem_cat.mpr (.inl hd),h⟩
    · exact ⟨d,mem_cat.mpr (.inr hd),h⟩

-- 给定父树空格的起点和目标插入点，找到首次停靠，不搜索排列。
def cut (i a : Cell) : Word Cell → Word Cell × Word Cell
  | [] => ([],[])
  | e :: p =>
    if i = a then ([],e :: p)
    else (e :: (cut i e.2 p).1, (cut i e.2 p).2)

theorem split_walk {i a b : Cell} {p : Word Cell} (w : Walk Adj a b p)
    (visit : i = a ∨ Hit i p) :
    p = (cut i a p).1 ++ (cut i a p).2 ∧
    Walk Adj a i (cut i a p).1 ∧ Walk Adj i b (cut i a p).2 := by
  induction w with
  | nil =>
    simp [Hit] at visit
    subst i
    exact ⟨rfl,.nil,.nil⟩
  | @cons a c b ps e tail ih =>
    by_cases h : i = a
    · subst i
      simp only [cut,if_true]
      exact ⟨rfl,.nil,.cons e tail⟩
    have vis := hit_cons.mp (visit.resolve_left h)
    obtain ⟨eq,pre,post⟩ := ih vis
    simp only [cut,if_neg h]
    exact ⟨congrArg (List.cons _) eq, .cons e pre,post⟩

def word : Tree → Word Cell
  | .dot _ => []
  | .box m => [(m.g,m.b),(m.b,m.a),(m.a,m.d),(m.d,m.g)]
  | .join a b x =>
    let lr := cut x a.root a.word
    Weave.insert lr.1 x b.root b.word lr.2

theorem endpoints {a b : Cell} {p : Word Cell} (w : Walk Adj a b p) (e : Step Cell)
    (he : e ∈ p) : (e.1 = a ∨ Hit e.1 p) ∧ Hit e.2 p := by
  refine ⟨?_,e,he,rfl⟩
  induction w with
  | nil => simp at he
  | @cons a c _ ps _ _ ih =>
    cases List.mem_cons.mp he with
    | inl eq => exact .inl (by rw [eq])
    | inr h => exact .inr (hit_cons.mpr (ih h))

def Compiles (t : Tree) : Prop :=
  TreeWalk Adj t.root t.word (t.marks.map tri) t.marks.length 0 t.dots.length ∧
    ∀ i, t.Has i ↔ i = t.root ∨ Hit i t.word

theorem Compiles.runs {t : Tree} (h : t.Compiles) : Walk Adj t.root t.root t.word :=
  (exact_tree h.1).1

theorem Compiles.inside {t : Tree} (h : t.Compiles) (e : Step Cell)
    (he : e ∈ t.word) : t.Has e.1 ∧ t.Has e.2 := by
  obtain ⟨l,r⟩ := endpoints h.runs e he
  exact ⟨(h.2 e.1).mpr l, (h.2 e.2).mpr (.inr r)⟩

theorem compile {t : Tree} (h : t.Good) : t.Compiles := by
  induction t with
  | dot c =>
    refine ⟨.point, ?_⟩
    simp [word, root, Has, Hit]
  | box m =>
    obtain ⟨e,f,i,j,gb,ga,gd,ba,bd,ad⟩ := links m
    refine ⟨.square e f i j gb ga gd ba bd ad,?_⟩
    intro c
    simp only [word, Has, root, Mark.labels, List.mem_cons, hit_cons]
    simp [Hit,or_assoc,or_comm,or_left_comm]
  | join a b x ia ib =>
    obtain ⟨ga,gb,inA,link,sep⟩ := h
    have par := ia ga
    have child := ib gb
    obtain ⟨eq,pre,post⟩ := split_walk par.runs ((par.2 _).mp inA)
    have bridge : ∀ u ∈ b.marks.map tri, Weave.apart (x,b.root) u := by
      intro u hu
      exact ⟨clear_out (sep _ inA) u hu,clear_root gb u hu⟩
    have tail : avoids (cut x a.root a.word).2 (b.marks.map tri) := by
      intro e he u hu
      have he' : e ∈ a.word := by rw [eq]; exact mem_cat.mpr (.inr he)
      have both := par.inside _ he'
      exact ⟨clear_out (sep _ both.1) u hu, clear_out (sep _ both.2) u hu⟩
    constructor
    · have full := par.1
      rw [eq] at full
      simp only [root,marks,dots,List.map_append,List.length_append,word]
      exact .graft full child.1 pre post link (symm link) bridge tail
    · intro c
      have vis := par.2 c
      rw [eq, hit_cat] at vis
      simp only [Has,vis,child.2,word,root,Weave.insert,hit_cat,hit_cons]
      have vx : x = a.root ∨ Hit x (cut x a.root a.word).1 ∨ Hit x (cut x a.root a.word).2 := by
        have h := (par.2 x).mp inA
        rwa [eq,hit_cat] at h
      constructor
      · rintro ((p | p | p) | p | p)
        · exact .inl p
        · exact .inr (.inl p)
        · exact .inr (.inr (.inr (.inr (.inr p))))
        · exact .inr (.inr (.inl p))
        · exact .inr (.inr (.inr (.inl p)))
      · rintro (p | p | p | p | p | p)
        · exact .inl (.inl p)
        · exact .inl (.inr (.inl p))
        · exact .inr (.inl p)
        · exact .inr (.inr p)
        · exact .inl (by rw [p]; exact vx)
        · exact .inl (.inr (.inr p))

def plan (t : Tree) := planned (t.marks.map tri)

theorem stable {t : Tree} {c : Cell} (out : ∀ m, m ∈ t.marks → c ∉ m.support) :
    t.plan c = c := by
  unfold plan
  generalize t.marks = ms at *
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have eq := ih (fun u h => out u (List.mem_cons.mpr (.inr h)))
    have h := out m (by simp)
    simp [Mark.support] at h
    simp [planned,eq,rotate,tri,h]

theorem stable_out {t : Tree} {c : Cell} (out : ¬ t.Has c) : t.plan c = c := by
  apply stable
  intro m hm h
  apply out
  apply has_mark hm
  simp [Mark.labels]
  simp [Mark.support] at h
  exact h.imp_right (fun u => u.imp_right Or.inl)

-- 每个坐标的终态独立于拼接次序。这里是与 Physical.Square 相同方向的逆像。
theorem square_map {t : Tree} (g : t.Good) (m : Mark) (h : m ∈ t.marks) :
    t.plan m.b = m.a ∧ t.plan m.d = m.b ∧ t.plan m.a = m.d ∧ t.plan m.g = m.g := by
  induction t with
  | dot => simp [marks] at h
  | box u =>
    have eq : m = u := by simpa [marks] using h
    subst u
    obtain ⟨_,_,_,_,gb,ga,gd,ba,bd,ad⟩ := links m
    simp [plan,marks,tri,planned,rotate,gb,ga,gd,Ne.symm ba,Ne.symm bd,Ne.symm ad]
  | join a b x ia ib =>
    obtain ⟨ga,gb,_,_,sep⟩ := g
    have pl (i : Cell) : (join a b x).plan i = a.plan (b.plan i) := by
      simp only [plan,marks,List.map_append,planned_append]
    rw [marks, mem_cat] at h
    cases h with
    | inl h =>
      have out (c : Cell) (hc : c ∈ m.labels) : b.plan c = c :=
        stable_out (sep _ (has_mark h hc))
      simp only [pl,out m.b (by simp [Mark.labels]),out m.d (by simp [Mark.labels]),
        out m.a (by simp [Mark.labels]),out m.g (by simp [Mark.labels])]
      exact ia ga h
    | inr h =>
      have out (c : Cell) (hc : c ∈ m.labels) : a.plan c = c :=
        stable_out (fun y => sep _ y (has_mark h hc))
      obtain ⟨u,v,w,z⟩ := ib gb h
      simp only [pl,u,v,w,z,out m.b (by simp [Mark.labels]),out m.d (by simp [Mark.labels]),
        out m.a (by simp [Mark.labels]),out m.g (by simp [Mark.labels]), and_self]

theorem cost {t : Tree} (g : t.Good) :
    t.word.length + 2 = 6*t.marks.length + 2*t.dots.length := by
  simpa using (exact_tree (compile g).1).2.2

theorem plan_ext {t u : Tree} (g : t.Good) (f : u.Good)
    (same : ∀ m, m ∈ t.marks ↔ m ∈ u.marks) : t.plan = u.plan := by
  funext c
  by_cases h : ∃ m, m ∈ t.marks ∧ c ∈ m.labels
  · obtain ⟨m,hm,hc⟩ := h
    obtain ⟨b,d,a,j⟩ := square_map g m hm
    obtain ⟨b',d',a',j'⟩ := square_map f m ((same _).mp hm)
    simp [Mark.labels] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp [b,d,a,j,b',d',a',j']
  have out (m : Mark) (hm : m ∈ t.marks) : c ∉ m.support := by
    intro hc
    apply h
    refine ⟨m,hm,?_⟩
    simp [Mark.labels]
    simp [Mark.support] at hc
    exact hc.imp_right (fun u => u.imp_right Or.inl)
  rw [stable out,stable (t := u) (c := c) (fun m hm => out m ((same _).mpr hm))]

#print axioms compile
#print axioms square_map
#print axioms plan_ext
#print axioms cost

end Tree
end Upper
