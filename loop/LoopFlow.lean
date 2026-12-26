-- 把无向 Hamilton 排列读为有向弧选择，只保留证明 SAT 所需的局部必要性质。
import LoopTriples
namespace LoopLock.Network
open LoopLock Pin

variable {α : Type}

structure Flow (S : α → Prop) (arc : α → α → Bool) (s t : α)
    (R : α → α → Prop) : Prop where
  edge : ∀ {x y}, R x y → S x ∧ S y ∧ arc x y=true
  enter : ∀ {x}, S x → x≠s → ∃ y, R y x
  leave : ∀ {x}, S x → x≠t → ∃ y, R x y
  enters : ∀ {x y z}, R x z → R y z → x=y
  leaves : ∀ {x y z}, R x y → R x z → y=z
  noBack : ∀ {x y}, R x y → ¬ R y x

def chosen (S : α → Prop) (rank : Pin α → Int) (x y : α) : Prop :=
  S x ∧ S y ∧ near (rank (O x)) (rank (I y))

variable [DecidableEq α] {S : α → Prop} {arc : α → α → Bool}
  {s t : α} {rank : Pin α → Int} {m : Int}

theorem DNet.another (g : DNet S arc s t) (L : Line (PinSet S) (Wired arc) rank m)
    {p : Pin α} (hp : PinSet S p) (ne : p≠I s) (ne' : p≠O t) (q : Pin α) :
    ∃ a, PinSet S a ∧ a≠q ∧ near (rank p) (rank a) ∧ Wired arc p a := by
  obtain ⟨a,b,ha,hb,d,na,nb⟩ := g.two L hp ne ne'
  by_cases z : a=q
  · subst q; exact ⟨b,hb,Ne.symm d,nb,L.adj _ _ hp hb nb⟩
  · exact ⟨a,ha,z,na,L.adj _ _ hp ha na⟩

theorem DNet.noReturn (g : DNet S arc s t) (L : Line (PinSet S) (Wired arc) rank m)
    {x y : α} (a : chosen S rank x y) (b : chosen S rank y x) : False := by
  have hx := a.1
  have hy := b.1
  have e := g.middle L hx
  have f := g.middle L hy
  have ax := e.1.middle e.2 (L.ne (x:=I x) (y:=O x) hx hx (by simp))
  have bx := e.2.middle a.2.2 (L.ne (x:=M x) (y:=I y) hx hy (by simp))
  have cx := a.2.2.middle f.1 (L.ne (x:=O x) (y:=M y) hx hy (by simp))
  have ay := f.1.middle f.2 (L.ne (x:=I y) (y:=O y) hy hy (by simp))
  have byy := f.2.middle b.2.2 (L.ne (x:=M y) (y:=I x) hy hx (by simp))
  have d := e.1.distinct
  omega

theorem DNet.flow (g : DNet S arc s t) (L : Line (PinSet S) (Wired arc) rank m) :
    Flow S arc s t (chosen S rank) := by
  constructor
  · intro x y h
    exact ⟨h.1,h.2.1,L.adj (O x) (I y) h.1 h.2.1 h.2.2⟩
  · intro x hx ne
    obtain ⟨a,ha,d,n,w⟩ := g.another L (p:=I x) hx (by simp [ne]) (by simp) (M x)
    obtain ⟨y,e,_⟩ := (wire_I w).resolve_left d
    subst a; exact ⟨y,ha,hx,n.flip⟩
  · intro x hx ne
    obtain ⟨a,ha,d,n,w⟩ := g.another L (p:=O x) hx (by simp) (by simp [ne]) (M x)
    obtain ⟨y,e,_⟩ := (wire_O w).resolve_left d
    subst a; exact ⟨y,hx,ha,n⟩
  · intro x y z a b
    have hx := a.1
    have hy := b.1
    have hz := a.2.1
    have t := (g.middle L hz).1.third a.2.2.flip b.2.2.flip
      (L.ne (x:=M z) (y:=O x) hz hx (by simp)) (L.ne (x:=M z) (y:=O y) hz hy (by simp))
    exact O.inj (L.inj (O x) (O y) hx hy t)
  · intro x y z a b
    have hx := a.1
    have hy := a.2.1
    have hz := b.2.1
    have t := (g.middle L hx).2.flip.third a.2.2 b.2.2
      (L.ne (x:=M x) (y:=I y) hx hy (by simp)) (L.ne (x:=M x) (y:=I z) hx hz (by simp))
    exact I.inj (L.inj (I y) (I z) hy hz t)
  · exact fun a b => g.noReturn L a b

theorem flow_of_hamilton {xs : List α} (e : Enumeration S xs) (g : DNet S arc s t)
    (h : Hamiltonian (nodes (expand xs)) (edges (expand xs) (wire arc))) :
    ∃ R, Flow S arc s t R := by
  obtain ⟨pi,ord,p⟩ := h
  have L := line_of_order e.expandEnum (wire_sym arc) ord p
  exact ⟨_,g.flow L⟩

#print axioms flow_of_hamilton
end LoopLock.Network
