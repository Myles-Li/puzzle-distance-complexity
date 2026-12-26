-- 对已给顶点序作块交换、反转和拼接。所有交换保留实际顶点的无重复枚举。
import LoopBatch
namespace LoopLock.Compare
open LoopLock.SumGraph LoopLock.Network

variable {vs a b c d : List Int}

theorem order_comp (o : Order vs a) (p : Order a b) : Order vs b :=
  ⟨p.diff,fun i => (p.members i).trans (o.members i)⟩

theorem transfer {a b c d : List Int} (o : Order a b) (p : Order c d)
    (disj : distinct (a++c)) : Order (a++c) (b++d) := by
  refine ⟨distinct_cat.mpr ⟨o.diff,p.diff,?_⟩,?_⟩
  · intro i l r
    exact (distinct_cat.mp disj).2.2 i ((o.members i).mp l) ((p.members i).mp r)
  · intro i; rw [mem_cat,mem_cat,o.members,p.members]

theorem exchange (e : distinct (a++b)) : Order (a++b) (b++a) := by
  obtain ⟨x,y,d⟩ := distinct_cat.mp e
  exact ⟨distinct_cat.mpr ⟨y,x,fun i h k => d i k h⟩,fun i => by rw [mem_cat,mem_cat,or_comm]⟩

theorem shuffle (e : distinct ((a++b)++(c++d))) :
    Order ((a++b)++(c++d)) ((a++c)++(b++d)) := by
  rw [List.append_assoc,List.append_assoc] at *
  have t := (distinct_cat.mp e).2.1
  rw [←List.append_assoc] at t
  have p := transfer (exchange (distinct_cat.mp t).1)
      (order_self (distinct_cat.mp t).2.1) t
  rw [List.append_assoc,List.append_assoc] at p
  exact transfer (order_self (distinct_cat.mp e).1) p e

theorem reverse_order (e : distinct a) : Order a a.reverse := by
  refine ⟨?_,fun _ => mem_rev⟩
  have r := uniq_rev (distinct_uniq e)
  suffices ∀ xs : List Int, uniq xs → distinct xs from this _ r
  intro xs h
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨h.1,ih h.2⟩

theorem concat_cat (x y : List (List Int)) :
    concatenate (x++y)=concatenate x++concatenate y := by
  induction x with
  | nil => rfl
  | cons i x ih => simp [concatenate,ih,List.append_assoc]

theorem concat_map (f : Int → Int) (xs : List (List Int)) :
    concatenate (xs.map (List.map f))=(concatenate xs).map f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [concatenate,ih,List.map_append]

theorem paths_all {es : List Slot} {ps : List (List Int)} :
    allPaths es ps ↔ ∀ p, p ∈ ps → path es p := by
  induction ps with
  | nil => simp [allPaths]
  | cons i ps ih =>
    rw [allPaths,ih]
    constructor
    · rintro ⟨h,t⟩ p m
      rcases List.mem_cons.mp m with e|e
      · subst p; exact h
      · exact t p e
    · intro h
      exact ⟨h _ (List.mem_cons_self _ _),fun _ m => h _ (List.mem_cons.mpr (Or.inr m))⟩

theorem paths_join {es : List Slot} {ps qs : List (List Int)}
    (p : allPaths es ps) (q : allPaths es qs) : allPaths es (ps++qs) :=
  paths_all.mpr (fun i m => (mem_cat.mp m).elim ((paths_all.mp p) i) ((paths_all.mp q) i))

theorem chain_map {es fs : List Slot} {x : Int} {xs : List Int} {f : Int → Int}
    (h : ∀ i j, adjacent es i j → adjacent fs (f i) (f j)) (p : chain es x xs) :
    chain fs (f x) (xs.map f) := by
  induction xs generalizing x with
  | nil => exact True.intro
  | cons i xs ih => exact ⟨h _ _ p.1,ih p.2⟩

theorem path_map {es fs : List Slot} {xs : List Int} {f : Int → Int}
    (h : ∀ i j, adjacent es i j → adjacent fs (f i) (f j)) (p : path es xs) :
    path fs (xs.map f) := by
  cases xs with
  | nil => exact False.elim p
  | cons i xs => exact chain_map h p

theorem paths_map {es fs : List Slot} {ps : List (List Int)} {f : Int → Int}
    (h : ∀ i j, adjacent es i j → adjacent fs (f i) (f j)) (p : allPaths es ps) :
    allPaths fs (ps.map (List.map f)) := by
  apply paths_all.mpr
  intro i m
  obtain ⟨u,a,e⟩ := List.mem_map.mp m
  subst i; exact path_map h ((paths_all.mp p) _ a)

theorem paths_raise {es fs : List Slot} {ps : List (List Int)}
    (h : ∀ i j, adjacent es i j → adjacent fs i j) (p : allPaths es ps) :
    allPaths fs ps := by
  have g := paths_map (f:=id) h p
  have e : (List.map (id : Int → Int))=id := by funext l; exact List.map_id _
  rw [e,List.map_id] at g; exact g

theorem chain_cat {es : List Slot} {x y : Int} {xs ys : List Int}
    (p : chain es x (xs++[y])) (q : chain es y ys) : chain es x (xs++y::ys) := by
  induction xs generalizing x with
  | nil => exact ⟨p.1,q⟩
  | cons i xs ih => exact ⟨p.1,ih p.2⟩

theorem path_splice {es : List Slot} {x y : Int} {xs ys : List Int}
    (a : chain es x xs) (b : chain es y ys) (cross : adjacent es x y) :
    path es ((x::xs).reverse++(y::ys)) := by
  induction xs generalizing x y ys with
  | nil => exact ⟨cross,b⟩
  | cons i xs ih =>
    have t := ih (x:=i) (y:=x) (ys:=y::ys) a.2 ⟨cross,b⟩ (Or.symm a.1)
    rw [List.reverse_cons,List.append_assoc]
    exact t

#print axioms shuffle
#print axioms path_splice
end LoopLock.Compare
