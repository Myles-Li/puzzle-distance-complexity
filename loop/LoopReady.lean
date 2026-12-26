-- 每个未满足分量可提供一条从连接点出发的备用路径。
import LoopSplice
namespace LoopLock.Compare
open LoopLock.SumGraph

def Hosted (ports : List Int) (ps : List (List Int)) : Prop :=
  ∀ p, p ∈ ps → ∃ x xs, p=x::xs ∧ x ∈ ports

def Ready (A : Batch) (a u : Nat) : Prop :=
  ∃ ps qs, Order A.vs (concatenate ps ++ concatenate qs) ∧
    allPaths A.es ps ∧ allPaths A.es qs ∧ Hosted A.ports ps ∧
    ps.length=u ∧ qs.length=a

theorem Hosted.map {ps : List (List Int)} {xs ys : List Int}
    (h : Hosted xs ps) (f : Int → Int) (ok : ∀ i, i ∈ xs → f i ∈ ys) :
    Hosted ys (ps.map (List.map f)) := by
  intro p m
  obtain ⟨r,hr,er⟩ := List.mem_map.mp m
  obtain ⟨i,q,e,t⟩ := h _ hr
  subst r; subst p
  exact ⟨_,_,rfl,ok _ t⟩

theorem Hosted.cat {ps qs : List (List Int)} {xs : List Int}
    (h : Hosted xs ps) (k : Hosted xs qs) : Hosted xs (ps++qs) :=
  fun i m => (mem_cat.mp m).elim (h i) (k i)

theorem Ready.add {A B : Batch} {a b u v : Nat} (p : Ready A a u) (q : Ready B b v) :
    Ready (plus A B) (a+b) (u+v) := by
  obtain ⟨ap,aq,ao,apath,abase,host,len,sz⟩ := p
  obtain ⟨bp,bq,bo,bpath,bbase,hst,ln,l⟩ := q
  refine ⟨ap.map (List.map (tag false)) ++ bp.map (List.map (tag true)),
    aq.map (List.map (tag false)) ++ bq.map (List.map (tag true)),?_,?_,?_,?_,?_,?_⟩
  · rw [concat_cat,concat_cat,concat_map,concat_map,concat_map,concat_map]
    have e := union_order ao bo
    rw [unionV,unionV,List.map_append,List.map_append] at e
    exact order_comp e (shuffle e.diff)
  · exact paths_join (paths_map (fun i j => (left_adj _ _ i j).mpr) apath)
      (paths_map (fun i j => (right_adj _ _ i j).mpr) bpath)
  · exact paths_join (paths_map (fun i j => (left_adj _ _ i j).mpr) abase)
      (paths_map (fun i j => (right_adj _ _ i j).mpr) bbase)
  · exact (host.map (tag false) (fun _ m => member_left.mpr m)).cat
      (hst.map (tag true) (fun _ m => member_right.mpr m))
  · simp [len,ln]
  · simp [sz,l]

theorem mate {ps qs : List (List Int)} {xs ys : List Int} {es : List Slot}
    (ap : allPaths es ps) (bp : allPaths es qs) (a : Hosted xs ps) (b : Hosted ys qs)
    (d : distinct (concatenate ps++concatenate qs))
    (edge : ∀ i j, i ∈ xs → j ∈ ys → adjacent es i j) :
    ∃ rs, allPaths es rs ∧ Order (concatenate ps++concatenate qs) (concatenate rs) ∧
      rs.length=max ps.length qs.length := by
  induction ps generalizing qs with
  | nil =>
    rw [concatenate,List.nil_append] at d ⊢
    exact ⟨qs,bp,order_self d,by simp⟩
  | cons p ps ih =>
    cases qs with
    | nil =>
      rw [show concatenate []=[] from rfl,List.append_nil] at d ⊢
      exact ⟨_,ap,order_self d,by simp⟩
    | cons q qs =>
      obtain ⟨i,u,hp,hi⟩ := a p (List.mem_cons_self _ _)
      obtain ⟨j,v,hq,hj⟩ := b q (List.mem_cons_self _ _)
      have combined : path es (p.reverse++q) := by
        subst p; subst q
        exact path_splice ap.1 bp.1 (edge i j hi hj)
      rw [concatenate,concatenate] at d
      have z := shuffle d
      have r := distinct_cat.mp z.diff
      obtain ⟨rs,e,o,l⟩ := ih ap.2 bp.2
        (fun w m => a w (List.mem_cons.mpr (Or.inr m)))
        (fun w m => b w (List.mem_cons.mpr (Or.inr m))) r.2.1
      have flip := transfer (reverse_order (distinct_cat.mp r.1).1)
        (order_self (distinct_cat.mp r.1).2.1) r.1
      refine ⟨(p.reverse++q)::rs,⟨combined,e⟩,?_,?_⟩
      · exact order_comp z (transfer flip o z.diff)
      · simp only [List.length_cons,l]; omega

#print axioms Ready.add
#print axioms mate
end LoopLock.Compare

namespace LoopLock.Compare
open LoopLock.SumGraph

theorem map_full {vs ws xs ys : List Int} (a : Order vs xs) (b : Order ws ys)
    {f g : Int → Int} (d : distinct (vs.map f++ws.map g)) :
    Order (vs.map f++ws.map g) (xs.map f++ys.map g) := by
  have prove : ∀ {us ps : List Int} {l : Int → Int},
      Order us ps → distinct (us.map l) → Order (us.map l) (ps.map l) := by
    intro us ps l t e
    refine ⟨distinct_map t.diff ?_,map_equiv t.members⟩
    intro i j hi hj
    exact map_inj e _ _ ((t.members _).mp hi) ((t.members _).mp hj)
  exact transfer (prove a (distinct_cat.mp d).1) (prove b (distinct_cat.mp d).2.1) d

theorem ready_join {A B : Batch} {a b u v : Nat} (p : Ready A a u) (q : Ready B b v)
    {f g : Int → Int} {es : List Slot}
    (d : distinct (A.vs.map f++B.vs.map g))
    (left : ∀ i j, adjacent A.es i j → adjacent es (f i) (f j))
    (right : ∀ i j, adjacent B.es i j → adjacent es (g i) (g j))
    (edge : ∀ i j, i ∈ A.ports → j ∈ B.ports → adjacent es (f i) (g j)) :
    ∃ pi, Order (A.vs.map f++B.vs.map g) pi ∧ pieces es pi≤a+b+max u v := by
  obtain ⟨ap,aq,ao,apath,abase,host,len,sz⟩ := p
  obtain ⟨bp,bq,bo,bpath,bbase,hst,ln,l⟩ := q
  have ord := map_full ao bo d
  rw [List.map_append,List.map_append,←concat_map,←concat_map,←concat_map,←concat_map] at ord
  have combined := order_comp ord (shuffle ord.diff)
  have r := distinct_cat.mp combined.diff
  have ha := host.map (ys:=A.ports.map f) f (fun _ m => List.mem_map.mpr ⟨_,m,rfl⟩)
  have hb := hst.map (ys:=B.ports.map g) g (fun _ m => List.mem_map.mpr ⟨_,m,rfl⟩)
  have z : ∀ i j, i ∈ A.ports.map f → j ∈ B.ports.map g → adjacent es i j := by
    intro i j a b
    obtain ⟨x,hx,e⟩ := List.mem_map.mp a
    obtain ⟨y,hy,t⟩ := List.mem_map.mp b
    subst i; subst j
    exact edge _ _ hx hy
  obtain ⟨rs,paths,o,count⟩ := mate (paths_map left apath) (paths_map right bpath) ha hb r.1 z
  have sem := order_comp combined (transfer o (order_self r.2.1) combined.diff)
  have all := paths_join paths (paths_join (paths_map left abase) (paths_map right bbase))
  have t := join_paths all
  rw [concat_cat,concat_cat,List.length_append,List.length_append,
    List.length_map,List.length_map,sz,l] at t
  rw [List.length_map,List.length_map,len,ln] at count
  rw [count] at t
  exact ⟨_,sem,Nat.le_trans t (by omega)⟩

theorem upper {A B : Batch} {a b u v : Nat} (va : Valid A) (vb : Valid B)
    (p : Ready A a u) (q : Ready B b v) :
    pc (points A B) (lines A B) ≤ a+b+max u v := by
  have d := (joined_graph va vb).points
  obtain ⟨pi,ord,cost⟩ := ready_join (es:=lines A B) p q (f:=tag false) (g:=tag true) d
    (fun i j h => old_edge va vb ((left_adj _ _ i j).mpr h))
    (fun i j h => old_edge va vb ((right_adj _ _ i j).mpr h))
    (fun _ _ hi hj => crosses hi hj)
  exact Nat.le_trans (pc_le d _ ord) cost

#print axioms ready_join
#print axioms upper
end LoopLock.Compare
