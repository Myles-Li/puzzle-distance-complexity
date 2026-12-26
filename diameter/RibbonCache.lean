-- SPDX-License-Identifier: MIT
-- 先生成一次稠密数组。接入顺序搜索中不再重建弧、四腿或深层顶点编号。
import RibbonComplete

namespace DirectedTRVB.Cache
open Marked Junction CutTree Cubic
variable {A W : Type} [DecidableEq W]

theorem array_get (a : Array A) (j : Nat) : a.get? j = a.data.get? j := by
  unfold Array.get?
  split
  · rename_i h
    exact (List.get?_eq_get (show j < a.data.length from h)).symm
  · rename_i h
    exact (List.get?_eq_none.mpr (Nat.le_of_not_lt h)).symm

theorem at_get (l : List A) (j : Nat) : l.get? j = atPos l j := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- 行号就是交口号。行中保持四根管的原次序。 -/
def rows (e : Enum W) (d : Digraph W) (b : Bool) : Array Tubes :=
  ((hubs e).map fun a => (arms d a).map (physicalPipe e b a)).toArray

def read (pool : Array Tubes) (j : Nat) : Tubes := (pool.get? j).getD []

def table (e : Enum W) (d : Digraph W) (b : Bool) (cost : Nat → Nat) : Net :=
  let pool := rows e d b
  ⟨read pool,cost⟩

theorem identical (e : Enum W) (d : Digraph W) (b : Bool) (cost : Nat → Nat) :
    table e d b cost = net e d b cost := by
  unfold table net encode
  apply congrArg (fun f => Net.mk f cost)
  funext j
  dsimp only
  rw [read,rows,array_get,Array.data_toArray,List.get?_map,at_get]
  cases atPos (hubs e) j <;> rfl

theorem height (e : Enum W) (d : Digraph W) (b : Bool) :
    (rows e d b).size = 6*e.seq.length+2 := by
  rw [rows,Array.size_toArray,List.length_map,hubs_len]

theorem data_valid (e : Enum W) (d : Digraph W) (b : Bool) {j : Nat}
    (h : j < (rows e d b).size) :
    let r := read (rows e d b) j
    r.length = 4 ∧ distinct r ∧ ∀ i, i ∈ r → i ∈ ids e := by
  have realj : real e j := by
    rw [rows,Array.size_toArray,List.length_map] at h
    have he := List.get?_eq_get h
    rw [at_get] at he
    exact ⟨_,at_inverse (hubs_clean e) he⟩
  change let r := (table e d b (fun _ => 0)).legs j
         r.length = 4 ∧ distinct r ∧ ∀ i, i ∈ r → i ∈ ids e
  rw [identical]
  exact ⟨leg_count _ _ _ _ realj,leg_distinct _ _ _ _ realj,fun _ => legs_in _ _ _ _ realj⟩

/-- 连续整数编号从 s 开始。 -/
def serial (s : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => s :: serial (s+1) n

theorem inside_shift [DecidableEq A] {l r : List A} (a : Apart (l ++ r))
    {x : A} (h : x ∈ r) : pos x (l ++ r) = l.length + pos x r := by
  induction l with
  | nil => simp
  | cons y l ih =>
    obtain ⟨hy,ha⟩ := a
    have ne : x ≠ y := fun eq => hy (mem_plus.mpr (Or.inr (eq ▸ h)))
    rw [List.cons_append,pos,if_neg ne,List.length_cons,ih ha]
    omega

theorem shift [DecidableEq A] {l r xs : List A} (s : Nat) (a : Apart (l ++ r))
    (h : ∀ x, x ∈ xs → x ∈ r) :
    xs.map (fun x => s+pos x (l++r)) = xs.map (fun x => s+l.length+pos x r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,inside_shift a (h x (by simp)),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)),Nat.add_assoc]

theorem serial_pos [DecidableEq A] {l : List A} (s : Nat) (a : Apart l) :
    l.map (fun x => s+pos x l) = serial s l.length := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    have t := shift (l:=[x]) (r:=l) (xs:=l) s a (fun _ h => h)
    rw [List.map_cons,List.length_cons,serial]
    rw [ih _ a.2] at t
    exact congr (congrArg List.cons (by simp [pos])) t

theorem rest_serial (e : Enum W) : rest e = serial 3 (3*count e - 1) := by
  have size : (ordinary e).length = 3*count e - 1 := by have := ordinary_len e; omega
  rw [← size]
  exact serial_pos 3 (ordinary_clean e)

def blockIds (k : Edge W → Bool) (s : Nat) : List W → List Nat
  | [] => []
  | w::ws => (if k (some w,true) then s+1 else s) :: (s+2) :: (s+3) :: (s+5) ::
      blockIds k (s+6) ws

def seeds (e : Enum W) (k : Edge W → Bool) :=
  (if k (none,true) then 1 else 0) :: blockIds k 2 e.seq

theorem included (k : Edge W → Bool) (ws : List W) (x : Hub W)
    (h : x ∈ gather (localKept k) ws) : x ∈ gather localHubs ws := by
  obtain ⟨w,hw,hx⟩ := mem_gather.mp h
  refine mem_gather.mpr ⟨w,hw,(hub_home x w).mpr ?_⟩
  simp only [localKept,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> rfl

theorem block_pos (k : Edge W → Bool) (ws : List W) (s : Nat)
    (a : Apart (gather localHubs ws)) :
    (gather (localKept k) ws).map (fun x => s+pos x (gather localHubs ws)) =
      blockIds k s ws := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [gather] at a
    have t := shift s a (included k ws)
    have clean : Apart (gather localHubs ws) := a.2.2.2.2.2.2
    rw [ih _ clean] at t
    rw [gather,gather,List.map_append,t,blockIds]
    cases eq : k (some w,true) <;>
      simp [localHubs,localKept,chosen,pos,eq]

theorem seeds_pos (e : Enum W) (k : Edge W → Bool) :
    (selection e k).map (idHub e) = seeds e k := by
  have a := hubs_clean e
  have t := shift (l:=[Hub.arc (none,false),Hub.arc (none,true)]) 0 a (included k e.seq)
  rw [block_pos _ _ _ a.2.2] at t
  simp only [Nat.zero_add,List.cons_append,List.nil_append] at t
  rw [selection,List.map_cons]
  exact congr (congrArg List.cons (by cases eq : k (none,true) <;> simp [idHub,hubs,chosen,eq,pos])) t

/-- 把与赋值无关的数组放在函数外。不同赋值可重复用同一份数组。 -/
def solve (e : Enum W) (pool : Array Tubes) (i : Bool) (k : Edge W → Bool) :=
  let l := seeds e k
  let u := Q (!i) :: serial 3 (3*count e - 1)
  arrange ⟨read pool,fun _ => 0⟩ l.length u l

theorem solve_eq (e : Enum W) (d : Digraph W) (b i : Bool) (k : Edge W → Bool) :
    solve e (rows e d b) i k = build e d b i (fun _ => 0) (insert k) := by
  rw [build,← identical,solve,← rest_serial,← seeds_pos]
  rfl

theorem reads (e : Enum W) (d : Digraph W) (b i : Bool) (k : Edge W → Bool) :
    let l := seeds e k
    let u := Q (!i) :: serial 3 (3*count e - 1)
    let g := table e d b (fun _ => 0)
    2*visits g l.length u l ≤ count e*(count e+3) := by
  dsimp only
  rw [identical,← rest_serial,← seeds_pos]
  exact reads_bound e d b i (insert k)

end DirectedTRVB.Cache
#print axioms DirectedTRVB.Cache.data_valid
#print axioms DirectedTRVB.Cache.solve_eq
#print axioms DirectedTRVB.Cache.reads

namespace AIG.Frame.Blueprint
open DirectedTRVB Bosboom Junction
variable {I G : Type} [DecidableEq I] [DecidableEq G]
    {d : Circuit I G} {is : Enum I} {gs : Enum G} {z : I}
    (b : Blueprint d is gs z)

def cache :=
  letI := b.q.eq
  Cache.rows b.names (graphFast b.q.plan) true

def cachedWitness : (I → Bool) → List Nat :=
  letI := b.q.eq
  let pool := b.cache
  fun x => Cache.solve b.names pool (x z) (labelFast b.q.plan x)

theorem cachedWitness_eq : b.cachedWitness = b.witness := by
  letI := b.q.eq
  funext x
  unfold cachedWitness cache
  exact Cache.solve_eq b.names (graphFast b.q.plan) true (x z) (labelFast b.q.plan x)

theorem cached_forward (l : Layers d) {x : I → Bool} (h : eval l x = true) :
    let a := b.panel
    let ws := b.cachedWitness x
    a.Accepts (x z) ws ∧ a.decode ws = x ∧ a.Labels ws x := by
  rw [cachedWitness_eq]
  exact b.forward l h

end AIG.Frame.Blueprint
#print axioms AIG.Frame.Blueprint.cachedWitness_eq
#print axioms AIG.Frame.Blueprint.cached_forward
