-- SPDX-License-Identifier: MIT
import RootGeometry

/-!
在根接主干和一个侧管的条件下，恢复普通交口的选择树。
证明普通多管分量没有剩余，并排除任何再次接到已选侧管的普通交口。
-/
namespace Physical
open TileCharge

variable {d : RootPlan} {k : Nat} {β : Pos k} {B : Board k}
variable {s vis : List Cell} {a : Zone} {zs os ss : Zones}
variable {i : Bool} {vs : List Nat}

def RootPlan.window (d : RootPlan) := d.scale+4

theorem Groups.trunk (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) :
    ∃ p, p ∈ a.sites ∧ (d.depth : Int) ≤ p.1+1 ∧ (d.depth : Int) ≤ p.2+1 := by
  obtain ⟨p,hp,q,e,tq⟩ := g.touch choice.primary
  have pos := st.primary (g.centre _ hp _ _ e tq) tq
  unfold RootPlan.trunk at pos
  unfold Adj at e
  exact ⟨p,hp,by omega,by omega⟩

theorem Groups.side (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) :
    ∃ p, p ∈ a.sites ∧ (d.tip i : Int) ≤ along i p+3 := by
  obtain ⟨p,hp,q,e,tq⟩ := g.touch choice.choice
  have pos := st.lateral (g.centre _ hp _ _ e tq) tq
  refine ⟨p,hp,?_⟩
  cases i <;> simp [RootPlan.branch,along,across,Adj] at pos e ⊢ <;> omega

theorem Groups.span (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) {p : Cell} (hp : p ∈ a.sites) :
    along i p + d.depth ≤ (a.sites.length : Int) := by
  obtain ⟨q,hq,px,py⟩ := g.trunk st choice
  obtain ⟨b,cover,span⟩ := g.root_conn.bbox
  have ax := cover _ hp
  have ay := cover _ hq
  have az := cover _ g.first
  unfold Junction.Box.inside at ax ay az
  simp only [corner0] at az
  unfold Junction.Box.span at span
  unfold along
  split <;> omega

theorem Groups.floor (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (choice : Selected d a i) :
    d.tip i + d.depth ≤ a.sites.length + 3 := by
  obtain ⟨x,hx,pos⟩ := g.side st choice
  have span := g.span st choice hx
  omega

theorem Groups.rate (g : Groups d s a zs os [] ss) :
    ∀ c, c ∈ os.map Zone.gap → Junction.rated d.g d.rate d.window c := by
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  have mem : z ∈ a::zs := List.mem_cons.mpr (.inr ((g.lists _).mpr (.inl hz)))
  have sc : 3*(d.window+1)+6 ≤ 4*d.D := by
    unfold RootPlan.window RootPlan.D
    have := d.large
    omega
  exact Junction.local_rate sc (g.conn _ mem).positive (fun _ => (g.main z hz).price)

-- 接触两个都已知的旧管，至少消耗两个臂位，最多新增两管。
theorem removal_two {u l : Junction.Tubes} {a b : Nat}
    (du : Junction.distinct u) (diff : a ≠ b) (na : a ∉ u) (nb : b ∉ u)
    (ha : a ∈ l) (hb : b ∈ l) :
    u.length + 2 ≤ (Junction.unvisited u l).length + l.length := by
  induction l generalizing u with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨ud,mem,len⟩ := Junction.drop_spec (x := x) du
    have ea : a ∉ Junction.dropId x u := fun h => na ((mem _).mp h).1
    have eb : b ∉ Junction.dropId x u := fun h => nb ((mem _).mp h).1
    rw [Junction.unvisited,List.length_cons]
    by_cases old : x ∈ u
    · have ax := (List.mem_cons.mp ha).resolve_left (fun e => na (e.symm ▸ old))
      have bx := (List.mem_cons.mp hb).resolve_left (fun e => nb (e.symm ▸ old))
      have sub := ih ud ea eb ax bx
      rw [if_pos old] at len
      omega
    rw [if_neg old] at len
    have hit : ∃ y, y ∈ xs ∧ y ∉ Junction.dropId x u := by
      by_cases eq : x = a
      · exact ⟨b,(List.mem_cons.mp hb).resolve_left (fun e => diff (eq.symm.trans e.symm)),eb⟩
      exact ⟨a,(List.mem_cons.mp ha).resolve_left (Ne.symm eq),ea⟩
    have sub := (Junction.removal ud).2.2.2 hit
    omega

theorem tree_old {u : Junction.Tubes} {a b : Nat} {g : Junction.Net}
    (tree : Junction.Tree g u vs) (du : Junction.distinct u) (diff : a ≠ b)
    (na : a ∉ u) (nb : b ∉ u) :
    ∀ v, v ∈ vs → a ∈ g.legs v → b ∉ g.legs v := by
  induction tree with
  | done => simp
  | @grow v u vs four _ count _ ih =>
    intro w hw ha hb
    rcases List.mem_cons.mp hw with eq | old
    · subst w
      have le := removal_two du diff na nb ha hb
      omega
    obtain ⟨du',mem,_⟩ := Junction.removal (l := g.legs v) du
    exact ih du' (fun x => na ((mem _).mp x).1) (fun x => nb ((mem _).mp x).1) w old ha hb

structure Recovery (d : RootPlan) (a : Zone) (os : Zones) (i : Bool) (vs : List Nat) : Prop where
  choice : Selected d a i
  tree : Junction.Tree d.g (d.remaining i) vs
  count : vs.length = d.t
  fixed : d.fixed ≤ money os
  full : ∀ z, z ∈ os → ∃ v, v ∈ vs ∧ z.arms = d.g.legs v ∧ z.arms.length = 4
  absent : ∀ z, z ∈ os → d.Q i ∉ z.arms

theorem Groups.extract (g : Groups d s a zs os [] ss)
    (st : RootStatic d β B) (f : Footprint d vis s) (budget : s.length ≤ d.allowance+1)
    (choice : Selected d a i) : ∃ vs, Recovery d a os i vs := by
  obtain ⟨du,sub,num,np,nq⟩ := st.remaining_info i
  have scale : 3*(d.window+1) ≤ d.rate := by
    unfold RootPlan.window RootPlan.rate RootPlan.D
    have := d.large
    omega
  have link := g.linked st f sub (by
    intro j hj
    rcases choice.only j hj with eq | eq
    · rwa [eq]
    rwa [eq]) (by simp)
  have spent : money os ≤ d.rate*d.t + d.window := by
    have floor := g.floor st choice
    have sum := g.cost
    have tip := d.tip_lo i
    unfold RootPlan.window
    unfold RootPlan.depth at floor
    unfold RootPlan.allowance RootPlan.fixed at budget
    omega
  obtain ⟨ws,rest,pick,tree,count,fee⟩ := Junction.recover (base := 0)
    (steps := 2*money os) scale num du link g.rate (by simp [money])
    (by omega)
  have loose : Junction.charge rest ≤ d.window := by omega
  have full : ∀ z, z ∈ os → ∃ v, v ∈ ws ∧ z.arms = d.g.legs v ∧ z.arms.length = 4 := by
    intro z hz
    have mem : z.gap ∈ os.map Zone.gap := List.mem_map.mpr ⟨z,hz,rfl⟩
    rcases origin pick mem with rejected | kept
    · have one := (one_pipe pick g.rate scale loose rejected).2
      have two := (g.prices _ mem).many.1
      omega
    exact kept
  refine ⟨ws,choice,tree,count,?_,full,?_⟩
  · unfold RootPlan.fixed
    omega
  intro z hz hq
  obtain ⟨v,hv,legs,four⟩ := full z hz
  have hp := (g.main z hz).pair v legs four i hq
  rw [legs] at hp hq
  exact tree_old tree du (st.different i).1 np nq v hv hp hq

theorem Walk.recovery (h : Walk β B β qs id β) (st : RootStatic d β B)
    (budget : qs.length ≤ d.limit) :
    ∃ s a zs os ss i vs, Footprint d ((β::qs).map emb) s ∧
      Groups d s a zs os [] ss ∧ Recovery d a os i vs := by
  obtain ⟨s,f⟩ := h.footprint st
  have le := h.short_footprint st budget f
  obtain ⟨a,zs,os,es,ss,g⟩ := st.groups f.uniq f.open_cells le f.start
  obtain ⟨empty,i,choice⟩ := g.choose st f le
  subst es
  obtain ⟨vs,r⟩ := g.extract st f le choice
  exact ⟨s,a,zs,os,ss,i,vs,f,g,r⟩

#print axioms Groups.extract
#print axioms Walk.recovery

end Physical
