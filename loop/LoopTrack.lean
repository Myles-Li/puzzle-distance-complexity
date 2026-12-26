-- 有向步道按实际起点、后续点列、终点表示。连接和反向由点列归纳证明。
import LoopTriples
namespace LoopLock.Network
open LoopLock Pin
variable {α : Type}

def Track (E : α → α → Bool) (x : α) : List α → α → Prop
  | [], z => x=z
  | y::ys, z => E x y=true ∧ Track E y ys z

def bridge (E : α → α → Bool) (x : α) (xs : List α) (z : α) : Prop :=
  Track E x (xs++[z]) z

def flipE (E : α → α → Bool) (x y : α) := E y x

variable {E : α → α → Bool} {x y z : α} {xs ys : List α}

theorem Track.cat (h : Track E x xs y) (g : Track E y ys z) :
    Track E x (xs++ys) z := by
  induction xs generalizing x with
  | nil => rw [Track] at h; subst x; exact g
  | cons i xs ih => exact ⟨h.1,ih h.2⟩

theorem Track.one (h : E x y=true) : Track E x [y] y := ⟨h,rfl⟩

theorem bridge.cat (h : bridge E x xs y) (g : bridge E y ys z) :
    bridge E x (xs++y::ys) z := by
  have e := Track.cat h g
  unfold bridge
  rw [List.append_assoc]
  rw [List.append_assoc] at e
  exact e

theorem bridge.flip (h : bridge E x xs z) : bridge (flipE E) z xs.reverse x := by
  induction xs generalizing x with
  | nil => exact Track.one h.1
  | cons i xs ih =>
    have t : bridge E i xs z := h.2
    have e := Track.cat (ih t) (Track.one (E:=flipE E) (x:=i) (y:=x) h.1)
    rw [List.reverse_cons]
    exact e

theorem bridge.around {l u : α} (h : bridge E l xs u)
    (a : E x l=true) (b : E u y=true) : bridge E x (l::(xs++[u])) y :=
  ⟨a,Track.cat h (Track.one b)⟩

theorem bridge.last {u : α} (h : bridge E x xs u)
    (e : E u y=true) : bridge E x (xs++[u]) y :=
  Track.cat h (Track.one e)

-- 展开为三点链后，沿有向相邻点编码为整数邻接。
variable [DecidableEq α]

def labels (full : List α) (xs : List α) : List Int :=
  (expand xs).map (code (expand full))

def compiled (full : List α) (E : α → α → Bool) : List Slot :=
  edges (expand full) (wire E)

theorem labels_cat (full xs ys : List α) :
    labels full (xs++ys) = labels full xs ++ labels full ys := by
  rw [labels,expand_cat,List.map_append]
  rfl

theorem compiled_link {full : List α} {a b : Pin α} (ha : owner a ∈ full)
    (hb : owner b ∈ full) (link : wire E a b=true) :
    adjacent (compiled full E) (code (expand full) a) (code (expand full) b) :=
  edge_of (expand_mem.mpr ha) (expand_mem.mpr hb) link (wire_ne link)

theorem left_edge {full : List α} (hx : x ∈ full) (E : α → α → Bool) :
    adjacent (compiled full E) (code (expand full) (I x)) (code (expand full) (M x)) :=
  compiled_link hx hx (by simp [wire])

theorem right_edge {full : List α} (hx : x ∈ full) (E : α → α → Bool) :
    adjacent (compiled full E) (code (expand full) (M x)) (code (expand full) (O x)) :=
  compiled_link hx hx (by simp [wire])

theorem Track.chain_tail {full : List α} (t : Track E x xs z)
    (sub : ∀ i, i ∈ x::xs → i ∈ full) :
    chain (compiled full E) (code (expand full) (O x)) (labels full xs) := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons y ys ih =>
    have rest := fun i m => sub i (List.mem_cons.mpr (Or.inr m))
    have hx := sub _ (List.mem_cons_self _ _)
    have hy := rest _ (List.mem_cons_self _ _)
    exact ⟨compiled_link (a:=O x) (b:=I y) hx hy t.1,
      left_edge hy E,right_edge hy E,ih t.2 rest⟩

theorem Track.path {full : List α} (t : Track E x xs z)
    (sub : ∀ i, i ∈ x::xs → i ∈ full) :
    path (compiled full E) (labels full (x::xs)) := by
  have hx := sub _ (List.mem_cons_self _ _)
  exact ⟨left_edge hx E,right_edge hx E,t.chain_tail sub⟩

theorem labels_order {S : α → Prop} {full : List α}
    (a : Enumeration S full) (b : Enumeration S xs) :
    Order (nodes (expand full)) (labels full xs) := code_order a.expandEnum b.expandEnum

theorem Track.hamilton {S : α → Prop} {full : List α} (t : Track E x xs z)
    (a : Enumeration S full) (b : Enumeration S (x::xs)) :
    Hamiltonian (nodes (expand full)) (compiled full E) :=
  ⟨_,labels_order a b,t.path (fun i hi => (a.mem i).mpr ((b.mem i).mp hi))⟩

#print axioms Track.hamilton
end LoopLock.Network

namespace LoopLock.Network
open LoopLock Pin
variable {α : Type} [DecidableEq α] {E : α → α → Bool}
  {x y z : α} {xs ys full : List α}

theorem Track.breaks (t : Track E x xs z) (sub : ∀ i, i ∈ x::xs → i ∈ full)
    (tail : List Int) :
    breaksFrom (compiled full E) (code (expand full) (O x)) (labels full xs++tail)
      = breaksFrom (compiled full E) (code (expand full) (O z)) tail := by
  induction xs generalizing x with
  | nil => rw [Track] at t; subst x; rfl
  | cons y ys ih =>
    have rest := fun i m => sub i (List.mem_cons.mpr (Or.inr m))
    have hx := sub _ (List.mem_cons_self _ _)
    have hy := rest _ (List.mem_cons_self _ _)
    have step := compiled_link (E:=E) (a:=O x) (b:=I y) hx hy t.1
    change breaksFrom _ _ (_::_::_::(labels full ys++tail)) = _
    rw [breaksFrom,gap,if_pos step,Nat.zero_add,
        breaksFrom,gap,if_pos (left_edge hy E),Nat.zero_add,
        breaksFrom,gap,if_pos (right_edge hy E),Nat.zero_add,ih t.2 rest]

theorem Track.two (t : Track E x xs z) (sub : ∀ i, i ∈ x::xs → i ∈ full)
    (hy : y ∈ full) (none : E z y≠true) :
    pieces (compiled full E) (labels full ((x::xs)++[y]))=2 := by
  have hx := sub _ (List.mem_cons_self _ _)
  have hz : z ∈ full := by
    clear none
    induction xs generalizing x with
    | nil => rw [Track] at t; exact t ▸ hx
    | cons i xs ih =>
      have rest := fun j m => sub j (List.mem_cons.mpr (Or.inr m))
      exact ih t.2 rest (rest _ (List.mem_cons_self _ _))
  have missing : ¬ adjacent (compiled full E) (code (expand full) (O z))
      (code (expand full) (I y)) := by
    intro a
    exact none (of_edge (x:=O z) (y:=I y) (xs:=expand full) (wire_sym E) (expand_mem.mpr hz) (expand_mem.mpr hy) a)
  rw [labels_cat]
  change 1+breaksFrom _ _ (_::_::(labels full xs++labels full [y]))=2
  rw [breaksFrom,gap,if_pos (left_edge hx E),Nat.zero_add,
      breaksFrom,gap,if_pos (right_edge hx E),Nat.zero_add,t.breaks sub]
  change 1+breaksFrom _ _ (_::_::_::[])=2
  rw [breaksFrom,gap,if_neg missing,breaksFrom,gap,if_pos (left_edge hy E),
      breaksFrom,gap,if_pos (right_edge hy E)]
  rfl

#print axioms Track.two
end LoopLock.Network
