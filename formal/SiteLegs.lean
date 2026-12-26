-- SPDX-License-Identifier: MIT
import SiteGrid
/-!
逐交口检查。局部折线的方向可以任意置换，管号集合必须与原图的四个关联完全相同。
-/
namespace Tiles.Job
open TileCharge Coarse Blocks DirectedTRVB Cubic RibbonLayout
variable {W : Type} [DecidableEq W] (j : Job W)

theorem q_in (r : Face) (s : Bool) :
    0∈(qGate r s).ids ∧ 4∈(qGate r s).ids ∧
    6∈(qGate r s).ids ∧ 7∈(qGate r s).ids := by
  cases r <;> cases s <;> decide
theorem p_in (r : Face) (s : Bool) :
    1∈(pGate r s).ids ∧ 2∈(pGate r s).ids ∧
    3∈(pGate r s).ids ∧ 4∈(pGate r s).ids := by
  cases r <;> cases s <;> decide
theorem arc_in (f g : Face) :
    0∈(dais f g).ids ∧ 1∈(dais f g).ids ∧
    2∈(dais f g).ids ∧ 3∈(dais f g).ids := by
  cases f <;> cases g <;> decide

theorem regular_id (h : Hub W) (t : Tube W) (a : t≠root) (b : t≠cut) :
    physicalPipe j.u true h t=idPipe j.u t := by
  rw [common_label j.u _ h t b]
  simp [virtualPipe,a,b]

def covers (h : Hub W) (t : Tube W) :=
  ∃ i, i∈(j.gate h).ids ∧ j.color (station h) i = physicalPipe j.u true h t

theorem q_spoke (w : W) (s k : Bool) : j.covers (.q w s) (.spoke w s k) := by
  obtain ⟨_,_,a,b⟩ := q_in (j.rigidSide (some w) s) s
  by_cases h : j.leadBit w s=k
  · refine ⟨6,a,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut]),←h]
    rfl
  · have e : (!j.leadBit w s)=k := by cases k <;> simp_all
    refine ⟨7,b,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut]),←e]
    rfl

theorem q_all (w : W) (s : Bool) {t : Tube W} (h : t∈arms j.d (.q w s)) :
    j.covers (.q w s) t := by
  obtain ⟨a,b,_⟩ := q_in (j.rigidSide (some w) s) s
  simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact j.q_spoke _ _ _
  · exact j.q_spoke _ _ _
  · refine ⟨0,a,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl
  · refine ⟨4,b,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl

theorem p_all (w : W) (s : Bool) {t : Tube W} (h : t∈arms j.d (.p w s)) :
    j.covers (.p w s) t := by
  obtain ⟨a,b,c,d⟩ := p_in (j.rigidSide (some w) s) s
  simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · refine ⟨4,d,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl
  · refine ⟨1,a,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl
  · refine ⟨2,b,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl
  · refine ⟨3,c,?_⟩
    rw [j.regular_id _ _ (by simp [root]) (by simp [cut])]
    rfl

theorem star_one (e : Edge W) (s b : Bool) {t : Tube W}
    (c : j.fColor e s b=physicalPipe j.u true (.arc e) t) :
    j.covers (.arc e) t := by
  obtain ⟨u,v,x,y⟩ := arc_in (j.far (.free e) 1) (j.near (.free e) 1)
  cases s <;> cases b
  · exact ⟨1,v,c⟩
  · exact ⟨0,u,c⟩
  · exact ⟨3,y,c⟩
  · exact ⟨2,x,c⟩

theorem regular_color (w : W) (s i : Bool) {t : Tube W}
    (h : t = .direct (some w) s ∨ t = .spoke w s i) :
    ∃ b, j.nodeTint (some w) s (j.channel (some w) s i b) = idPipe j.u t := by
  by_cases q : j.leadBit w s=i
  · rw [←q] at h ⊢
    rcases h with rfl|rfl
    · exact ⟨true,by simp [channel,nodeTint]⟩
    · exact ⟨false,by simp [channel,nodeTint]⟩
  · have k : (!j.leadBit w s)=i := by cases i <;> simp_all
    rcases h with rfl|rfl
    · exact ⟨false,by simp [channel,q,nodeTint]⟩
    · refine ⟨true,?_⟩
      simp [channel,q,nodeTint,k]

theorem arc_half (e : Edge W) (s : Bool) {t : Tube W}
    (v : V W) (i : Bool)
    (hv : (if s then e.1 else j.d.target e) = v)
    (hi : (if s then e.2 else j.d.slot e) = i)
    (h : t=Tube.direct v s ∨ t=attach v s i) : j.covers (.arc e) t := by
  have lift : (∃ b, j.nodeTint v s (j.channel v s i b) =
      physicalPipe j.u true (.arc e) t) → j.covers (.arc e) t := by
    rintro ⟨b,z⟩
    exact j.star_one e s b (by simp only [fColor,hv,hi]; exact z)
  apply lift
  cases v with
  | some w =>
    obtain ⟨b,g⟩ := j.regular_color w s i h
    refine ⟨b,?_⟩
    rw [g,j.regular_id _ _ (by rcases h with rfl|rfl <;> simp [root,attach])
      (by rcases h with rfl|rfl <;> simp [cut,attach])]
  | none =>
    cases s
    · rw [j.regular_id _ _ (by rcases h with rfl|rfl <;> simp [root,attach])
        (by rcases h with rfl|rfl <;> simp [cut,attach])]
      rcases h with rfl|rfl
      · exact ⟨i,by simp [channel,nodeTint]⟩
      · exact ⟨!i,by cases i <;> rfl⟩
    · have eq : e=tip true i := by
        simp only [↓reduceIte] at hv hi
        cases i <;> exact Prod.ext hv hi
      rw [eq,tip_tag]
      rcases h with rfl|rfl
      · exact ⟨!i,by cases i <;> simp [virtualPipe,channel,nodeTint,rootTint,root]⟩
      · exact ⟨i,by cases i <;> simp [virtualPipe,channel,nodeTint,rootTint,attach,cut,root]⟩

theorem local_legs (v : Hub W) (t : Tube W) (m : t∈arms j.d v) : j.covers v t := by
  cases v with
  | q => exact j.q_all _ _ m
  | p => exact j.p_all _ _ m
  | arc e =>
    simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with a|a|a
    · exact j.arc_half e true e.1 e.2 rfl rfl (.inl a)
    · exact j.arc_half e true e.1 e.2 rfl rfl (.inr a)
    · exact j.arc_half e false (j.d.target e) (j.d.slot e) rfl rfl a

theorem legCover (cost : Nat → Nat) (v : Nat) (r : j.picture.develop.real v) :
    Junction.within ((net j.u j.d true cost).legs v)
      (j.picture.develop.hub v).ids := by
  obtain ⟨h,rfl⟩ := r
  intro k m
  rw [net,encoded] at m
  obtain ⟨t,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,b,d⟩ := j.local_legs h t a
  change _∈(Chart.tint (j.picture.gate (idHub j.u h))
    (j.picture.tint (j.picture.box (idHub j.u h)))).ids
  rw [j.atGate,j.atBox,j.tint (j.station_legal h),←d]
  change _∈(j.gate h).ids.map (j.color (station h))
  exact List.mem_map.mpr ⟨i,b,rfl⟩

theorem pin_exists {g : Fork} {k : Nat} (m : k∈g.ids) : ∃ q, g.pin q k := by
  simp [Fork.ids] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨westOf g.pos,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨eastOf g.pos,.inr (.inl ⟨rfl,rfl⟩)⟩
  · exact ⟨northOf g.pos,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩
  · exact ⟨southOf g.pos,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩

theorem plain (ok : j.picture.Sound j.m P Q) (k : Nat) (m : k∈rest j.u) :
    ∃ b i, j.picture.develop.Used b i ∧ j.picture.tint b i=k := by
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := (ordinary_iff j.u _).mp h
  let v := ends j.d t false
  have z := (pin_at j.u j.d true (fun _ => 0) b v).mpr (Or.inl rfl)
  simp only [label,virtualPipe,if_neg a,if_neg b] at z
  have u : j.picture.develop.real (idHub j.u v) := ⟨v,rfl⟩
  obtain ⟨q,e⟩ := pin_exists (j.legCover _ _ u _ z)
  obtain ⟨i,g,d⟩ := (ok.verified.pin _ u q _).mp e
  exact ⟨_,i,⟨_,q,g⟩,d⟩

#print axioms legCover
#print axioms plain
end Tiles.Job

