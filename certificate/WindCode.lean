-- SPDX-License-Identifier: MIT
-- 可执行拼圈。每次在两个子圈各截一条已指定的共面边，再交叉接起。只线性扫描子圈。
import Twins

namespace Upper.Pipe
open TileCharge Units Side

deriving instance DecidableEq for TileCharge.Mark
deriving instance DecidableEq for Hop

def locateHop (e : Hop) : List Hop → List Hop × List Hop
  | [] => ([],[])
  | h::t =>
    if e = h then ([],t)
    else let z := locateHop e t
         (h::z.1,z.2)

def unroll (e : Hop) (s : List Hop) :=
  let parts := locateHop e s
  parts.2 ++ parts.1

theorem locate_eq {e : Hop} {s : List Hop} (mem : e ∈ s) :
    s = (locateHop e s).1 ++ (e::(locateHop e s).2) := by
  induction s with
  | nil => contradiction
  | cons h s ih =>
    by_cases eq : e = h
    · subst h
      simp [locateHop]
    simp only [locateHop,if_neg eq,List.cons_append]
    exact congrArg (List.cons h) (ih ((List.mem_cons.mp mem).resolve_left eq))

theorem cut_points {x y : Cell} {l r : List Hop} {e : Hop} (h : Track x (l ++ (e::r)) y) :
    Track x l e.src ∧ Track e.dst r y := by
  induction l generalizing x with
  | nil =>
    cases h with
    | step _ tail => exact ⟨.nil,tail⟩
  | cons a l ih =>
    cases h with
    | step first tail =>
      obtain ⟨pre,post⟩ := ih tail
      exact ⟨.step first pre,post⟩

theorem unroll_correct {s : List Hop} {e : Hop} (h : Loop s) (mem : e ∈ s) :
    Track e.dst (unroll e s) e.src ∧ SameSpace (net s) (net (e::unroll e s)) ∧
      (∀ v, v ∈ s ↔ v = e ∨ v ∈ unroll e s) := by
  generalize eq : unroll e s = out
  have split : ∃ l r, s = l ++ (e::r) ∧ out = r ++ l :=
    ⟨_,_,locate_eq mem,eq.symm⟩
  obtain ⟨l,r,rfl,rfl⟩ := split
  obtain ⟨_,track⟩ := h
  obtain ⟨left,right⟩ := cut_points track
  refine ⟨right.append left,?_,?_⟩
  · rw [net_cat,net_cons e (r ++ l),net_cat]
    exact SameSpace.swap (net l) (net (e::r))
  intro v
  rw [mem_cat,List.mem_cons,mem_cat]
  simp only [or_assoc,or_comm,or_left_comm]

def reroute (s t : List Hop) (a b p q : Hop) :=
  (p :: unroll b t) ++ (q :: unroll a s)

theorem reroute_correct {s t : List Hop} {a b p q : Hop}
    (h : Loop s) (k : Loop t) (ha : a ∈ s) (hb : b ∈ t)
    (fwd : Rewire a b p) (rev : Rewire b a q) :
    let u := reroute s t a b p q
    Loop u ∧ SameSpace (net s ++ net t) (net u) ∧
      (∀ e ∈ s, e ≠ a → e ∈ u) ∧ (∀ e ∈ t, e ≠ b → e ∈ u) := by
  obtain ⟨lp,ls,lc⟩ := unroll_correct h ha
  obtain ⟨rp,rs,rc⟩ := unroll_correct k hb
  obtain ⟨px,py,pv⟩ := fwd
  obtain ⟨qx,qy,qv⟩ := rev
  have first : Track p.src (p::unroll b t) q.src := by
    apply Track.step pv
    rwa [py,qx]
  have last : Track q.src (q::unroll a s) p.src := by
    apply Track.step qv
    rwa [qy,px]
  unfold reroute
  refine ⟨⟨_,first.append last⟩,?_,?_,?_⟩
  · have lq : SameSpace (net (a::unroll a s)) (net (q::unroll a s)) :=
      (SameSpace.box (m := a.m) (n := q.m) qy.symm).cat (SameSpace.refl (net (unroll a s)))
    have rp' : SameSpace (net (b::unroll b t)) (net (p::unroll b t)) :=
      (SameSpace.box (m := b.m) (n := p.m) py.symm).cat (SameSpace.refl (net (unroll b t)))
    rw [net_cat]
    exact (SameSpace.swap _ _).trans ((rs.trans rp').cat (ls.trans lq))
  · intro e he ne
    exact mem_cat.mpr (.inr (List.mem_cons.mpr (.inr (((lc e).mp he).resolve_left ne))))
  intro e he ne
  exact mem_cat.mpr (.inl (List.mem_cons.mpr (.inr (((rc e).mp he).resolve_left ne))))

def sew (p q : Cell) (d : Side) (s t : List Hop) :=
  let a := wall p d
  let b := wall q d.opp
  reroute s t a b (stitch a.src b.dst) (stitch b.src a.dst)

def Mosaic.windList : Mosaic → List Hop
  | .brick p k => k.edges p
  | .glue l r p q d => sew p q d l.windList r.windList

theorem Mosaic.windList_ok {a : Mosaic} (valid : a.Legal) : a.Wound a.windList := by
  induction a with
  | brick p k => exact ⟨k.loop _,SameSpace.refl _,fun _ _ e => e⟩
  | glue l r p q d ia ib =>
    obtain ⟨hl,hr,lp,rq,fit,_⟩ := valid
    obtain ⟨sl,space,doors⟩ := ia hl
    obtain ⟨tl,place,caps⟩ := ib hr
    obtain ⟨fwd,rev⟩ := fit_stitches fit
    obtain ⟨loop,same,old,new⟩ := reroute_correct sl tl (doors _ _ lp) (caps _ _ rq)
      (p := stitch (wall p d).src (wall q d.opp).dst)
      (q := stitch (wall q d.opp).src (wall p d).dst)
      ⟨rfl,rfl,stitch_ok fwd⟩ ⟨rfl,rfl,stitch_ok rev⟩
    refine ⟨loop,(space.cat place).trans same,?_⟩
    intro x f hf
    rcases hf with ⟨h,k⟩ | ⟨h,k⟩
    · apply old _ (doors _ _ h)
      intro eq
      obtain ⟨i,j⟩ := wall_inj eq
      exact k.elim (fun no => no i) (fun no => no j)
    apply new _ (caps _ _ h)
    intro eq
    obtain ⟨i,j⟩ := wall_inj eq
    exact k.elim (fun no => no i) (fun no => no j)

theorem Mosaic.windList_length {a : Mosaic} (valid : a.Legal) : a.windList.length = a.count :=
  (net_counts a.windList).1.symm.trans (windList_ok valid).count.1

-- 计费单位为一次合并中两条子圈的长度之和；每项只被扫描有界的常数次。
def Mosaic.scans : Mosaic → Nat
  | .brick _ _ => 0
  | .glue l r _ _ _ => l.scans + r.scans + l.windList.length + r.windList.length

theorem Mosaic.two (a : Mosaic) : 2 ≤ a.count := by
  induction a with
  | brick _ k => cases k <;> simp [count]
  | glue l r _ _ _ hl hr => rw [count]; omega

theorem Mosaic.scan_bound {a : Mosaic} (valid : a.Legal) : a.scans ≤ a.count * a.count := by
  induction a with
  | brick _ _ => exact Nat.zero_le _
  | glue l r p q d il ir =>
    have hl := il valid.1
    have hr := ir valid.2.1
    have x : l.count ≤ l.count*r.count := Nat.le_mul_of_pos_right _ (by have := r.two; omega)
    have y : r.count ≤ r.count*l.count := Nat.le_mul_of_pos_right _ (by have := l.two; omega)
    rw [scans,windList_length valid.1,windList_length valid.2.1,count,
      Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega

#print axioms Mosaic.windList_ok
#print axioms Mosaic.windList_length
#print axioms Mosaic.scan_bound

-- MARKER
end Upper.Pipe
