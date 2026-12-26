-- SPDX-License-Identifier: MIT
import MDVWell
/-!
一格交换保持位置表无重复。每个严格步使局部曼哈顿和下降恰好一。
因而任意成功访问的步数都固定，与调用顺序无关。
-/
namespace MDVisit
set_option maxHeartbeats 850000
variable {p : Piece} {s t : Stock} {x y z : Cell} {w : Word} {loose : Bool}

theorem vacant_off (h : Vacant s x) : x∉s.map Prod.fst := by
  intro mem
  obtain ⟨⟨a,b⟩,hit,e⟩ := List.mem_map.mp mem
  exact h b ((show a=x from e) ▸ hit)

theorem fixed_off (h : y∉s.map Prod.fst) : move s x y=s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨u,v⟩ := a
    have ne : u≠y := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have rest := ih (fun m => h (List.mem_cons_of_mem _ m))
    simp only [move,List.map_cons,ne,if_neg] at rest ⊢
    rw [rest]; rfl

theorem move_uses (h : z∈(move s x y).map Prod.fst) :
    z=x ∨ z∈s.map Prod.fst := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  split
  · exact Or.inl rfl
  exact Or.inr (List.mem_map.mpr ⟨b,hb,rfl⟩)

theorem fresh_after (free : x∉s.map Prod.fst) (h : MDScene.Fresh (s.map Prod.fst)) :
    MDScene.Fresh ((move s x y).map Prod.fst) := by
  induction s with
  | nil => trivial
  | cons a s ih =>
    obtain ⟨u,v⟩ := a
    have ne : u≠x := fun e => free (List.mem_cons.mpr (Or.inl e.symm))
    have tail : x∉s.map Prod.fst := fun m => free (List.mem_cons_of_mem _ m)
    obtain ⟨off,clean⟩ := h
    have induct := ih tail clean
    change MDScene.Fresh (((if u=y then (x,v) else (u,v))::move s x y).map Prod.fst)
    split
    · rename_i e
      subst y
      rw [fixed_off off]
      exact ⟨tail,clean⟩
    exact ⟨fun m => (move_uses m).elim ne off,induct⟩

theorem price_move (h : MDScene.Fresh (s.map Prod.fst)) (m : (y,z)∈s)
    (lower : md x z+1=md y z) : amount (move s x y)+1=amount s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨u,v⟩ := a
    obtain ⟨off,clean⟩ := h
    change amount ((if u=y then (x,v) else (u,v))::move s x y)+1=_
    rcases List.mem_cons.mp m with eq|tail
    · cases eq
      rw [if_pos rfl,fixed_off off,amount,amount]; omega
    have ne : u≠y := by
      intro e
      exact off (List.mem_map.mpr ⟨(y,z),tail,e.symm⟩)
    rw [if_neg ne,amount,amount]
    have := ih clean tail
    omega

theorem settled_price (h : Settled s) : amount s=0 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨u,v⟩ := a
    have eq := h u v (List.Mem.head _)
    have zero := ih (fun x z m => h x z (List.mem_cons_of_mem _ m))
    simp [amount,eq,zero,md]

theorem Play.length (h : Play false s w t) (first : MDScene.Fresh (s.map Prod.fst))
    (last : Settled t) : w.length=amount s := by
  induction h with
  | nil => exact (settled_price last).symm
  | cons act _ ih =>
    obtain ⟨_,free,z,m,f⟩ := act
    rw [List.length_cons,ih (fresh_after (vacant_off free) first) last]
    exact price_move first m (f.resolve_left (by decide))

theorem Well.valid_length (h : Well p) (v : Valid p w) : w.length=amount p.tiles := by
  obtain ⟨_,_,play,settled⟩ := v
  exact play.length h.sourceFresh settled

theorem Well.length {calls : Word} (h : Well p) (v : Legal p calls) :
    ∃ parts, Visits p calls parts ∧ Physical p false (join parts) ∧
      (join parts).length=amount p.tiles := by
  obtain ⟨parts,vs,valid⟩ := v
  exact ⟨_,vs,valid,h.valid_length valid⟩

#print axioms Well.length

end MDVisit
