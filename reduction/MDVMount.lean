-- SPDX-License-Identifier: MIT
import MDWords
/-!
独立横纵反射再平移。安装在逐步关系、访问分解、曼哈顿和及入口出口表上
均可逆，因此局部的必要条件与充分条件都能搬到格图。
-/
namespace MDVisit
set_option maxHeartbeats 1000000
namespace Mount

def inv (m : Mount) : Mount :=
  ⟨(if m.flipX then m.base.1 else -m.base.1,
     if m.flipY then m.base.2 else -m.base.2), m.flipX,m.flipY⟩

variable (m : Mount) {x y : Cell} {s t : Stock} {p : Piece} {w : Word}
    {loose : Bool} {q : Option Cell} {parts : List Word}

theorem undo (x : Cell) : m.inv.atCell (m.atCell x)=x := by
  apply Prod.ext <;> simp only [inv,atCell] <;> split <;> omega

theorem inj (e : m.atCell x=m.atCell y) : x=y := by
  rw [← m.undo x,← m.undo y,e]

theorem metric (x y : Cell) : md (m.atCell x) (m.atCell y)=md x y := by
  simp only [md,atCell]
  split <;> split <;> omega

theorem eq_iff : m.atCell x=m.atCell y ↔ x=y := ⟨m.inj,congrArg _⟩

theorem inside (x : Cell) (l : List Cell) : m.atCell x∈l.map m.atCell ↔ x∈l := by
  simp [List.mem_map,m.eq_iff]

theorem mapped (x y : Cell) (s : Stock) : (m.atCell x,m.atCell y)∈m.map s ↔ (x,y)∈s := by
  simp [map,List.mem_map,pair,m.eq_iff]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl,rfl⟩
    exact h
  exact fun h => ⟨(x,y),h,rfl,rfl⟩

theorem reverse_cells (l : List Cell) :
    (l.map m.atCell).map m.inv.atCell=l := by
  simp [List.map_map,Function.comp_def,undo]

theorem reverse_word (w : Word) : m.inv.map (m.map w)=w := by
  simp [map,List.map_map,Function.comp_def,pair,undo]

theorem reverse_piece (p : Piece) : m.inv.install (m.install p)=p := by
  simp only [install,reverse_cells,reverse_word]

theorem move_eq (s : Stock) (x y : Cell) :
    m.map (move s x y)=move (m.map s) (m.atCell x) (m.atCell y) := by
  simp only [map,move,List.map_map,Function.comp_def,pair,m.eq_iff]
  apply congrArg (fun f => s.map f)
  funext a; split <;> rfl

theorem mass (s : Stock) : amount (m.map s)=amount s := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    change md (m.atCell x) (m.atCell y)+amount (m.map l)=md x y+amount l
    rw [m.metric,ih]

theorem free (h : Vacant s x) : Vacant (m.map s) (m.atCell x) := by
  intro z mem
  obtain ⟨⟨a,b⟩,hit,e⟩ := List.mem_map.mp mem
  exact h b (m.inj (show m.atCell a=m.atCell x from congrArg Prod.fst e) ▸ hit)

theorem fixed (h : Settled s) : Settled (m.map s) := by
  intro x z mem
  obtain ⟨⟨a,b⟩,hit,e⟩ := List.mem_map.mp mem
  cases e
  exact congrArg _ (h a b hit)

theorem step (h : Step loose s x y) :
    Step loose (m.map s) (m.atCell x) (m.atCell y) := by
  obtain ⟨near,empty,z,hit,ok⟩ := h
  exact ⟨(m.metric _ _).trans near,m.free empty,m.atCell z,(m.mapped _ _ _).mpr hit,
    by rw [m.metric,m.metric]; exact ok⟩

theorem play (h : Play loose s w t) : Play loose (m.map s) (m.map w) (m.map t) := by
  induction h with
  | nil => exact .nil
  | cons act _ ih =>
    rw [m.move_eq] at ih
    exact .cons (m.step act) ih


theorem placed (x : Cell) : m.atCell (m.inv.atCell x)=x := by
  apply Prod.ext <;> simp only [inv,atCell] <;> split <;> omega

theorem beginning (h : Begin p q x) :
    Begin (m.install p) (q.map m.atCell) (m.atCell x) := by
  cases q with
  | none => exact (m.inside _ _).mpr h
  | some => exact congrArg m.atCell h

theorem after_eq (p : Piece) (x : Cell) :
    (after p x).map m.atCell = after (m.install p) (m.atCell x) := by
  simp only [after,install,m.inside]
  split <;> rfl

theorem shape (h : Shape p q w) : Shape (m.install p) (q.map m.atCell) (m.map w) := by
  induction h with
  | nil => exact .nil
  | cons start hit _ ih =>
    rw [m.after_eq] at ih
    exact .cons (m.beginning start)
      (hit.imp ((m.inside _ _).mpr) ((m.inside _ _).mpr)) ih

theorem visit (h : Visit p x w y) :
    Visit (m.install p) (m.atCell x) (m.map w) (m.atCell y) := by
  induction h with
  | stop yes no => exact .stop ((m.inside _ _).mpr yes) (mt (m.inside _ _).mp no)
  | next yes _ ih => exact .next ((m.inside _ _).mpr yes) ih

theorem visits (h : Visits p w parts) :
    Visits (m.install p) (m.map w) (parts.map m.map) := by
  induction h with
  | nil => exact .nil
  | cons entry run _ ih => exact .cons ((m.inside _ _).mpr entry) (m.visit run) ih

theorem join_eq (xs : List Word) : join (xs.map m.map)=m.map (join xs) := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,join,ih,join]
    exact (List.map_append m.pair _ _).symm

theorem physical (h : Physical p loose w) : Physical (m.install p) loose (m.map w) := by
  obtain ⟨shape,_,steps,settled⟩ := h
  exact ⟨m.shape shape,_,m.play steps,m.fixed settled⟩

theorem legal (h : Legal p w) : Legal (m.install p) (m.map w) := by
  obtain ⟨parts,vs,h⟩ := h
  refine ⟨_,m.visits vs,?_⟩
  rw [m.join_eq]
  exact m.physical h

theorem extra (h : Extra p w) : Extra (m.install p) (m.map w) := by
  obtain ⟨parts,vs,h,len⟩ := h
  refine ⟨_,m.visits vs,?_⟩
  rw [m.join_eq]
  refine ⟨m.physical h,?_⟩
  change (m.map (join parts)).length=amount (m.map p.tiles)+2
  rw [m.mass,map,List.length_map,len]

end Mount

theorem mount_legal_iff (m : Mount) (p : Piece) (cs : Word) :
    Legal (m.install p) (m.map cs) ↔ Legal p cs := by
  refine ⟨fun h => ?_,m.legal⟩
  have a := m.inv.legal h
  rwa [m.reverse_piece,m.reverse_word] at a

theorem mount_extra_iff (m : Mount) (p : Piece) (cs : Word) :
    Extra (m.install p) (m.map cs) ↔ Extra p cs := by
  refine ⟨fun h => ?_,m.extra⟩
  have a := m.inv.extra h
  rwa [m.reverse_piece,m.reverse_word] at a

#print axioms mount_legal_iff
#print axioms mount_extra_iff

end MDVisit
