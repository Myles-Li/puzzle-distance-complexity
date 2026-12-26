-- 一件货物在一维上的注入、终止和正反线选择。平箱也按微箱坐标选择符号。
import sparse.FrameCross
namespace Rated
open SlideCore SharedGrid SharedLine.Spot TimedDrain
variable {D n M N i x y z j l a c d0 u t P k b H h J cap sup R s d : Nat}
    {f : Plane k b} {m : Map}

structure Leg where
  index : Nat
  role : Nat
  level : Nat
  first : Nat
  last : Nat
  input : Nat
  output : Nat

def Leg.on (e : Leg) (k R : Nat) :=
  e.index<k ∧ e.role<2 ∧ e.level<R ∧ e.first<k ∧ e.last<k ∧ e.input<R ∧ e.output<R
def Leg.inlet (e : Leg) (d s : Nat) := block d e.first (e.input*s)
def Leg.endpt (e : Leg) (d s : Nat) := block d e.last (e.output*s)
def Leg.number (e : Leg) (d s : Nat) :=
  4*e.index+2*e.role+(if e.inlet d s≤e.endpt d s then 0 else 1)
def Leg.start (e : Leg) (k d s : Nat) := code (k*d) (e.number d s) (e.inlet d s)
def Leg.stop (e : Leg) (k d s : Nat) := code (k*d) (e.number d s) (e.endpt d s)

def FitsWidth (k d R s : Nat) := 0<k ∧ 0<R ∧ 0<s ∧ R*s≤d
variable {e : Leg}

theorem FitsWidth.pos (w : FitsWidth k d R s) : 0<k*d :=
  Nat.mul_pos w.1 (Nat.lt_of_lt_of_le (Nat.mul_pos w.2.1 w.2.2.1) w.2.2.2)
theorem FitsWidth.place (w : FitsWidth k d R s) (xR : x<R) : x*s<d := by
  have := Nat.mul_lt_mul_of_pos_right xR w.2.2.1
  exact Nat.lt_of_lt_of_le this w.2.2.2

theorem Mesh.wide (v : Mesh k b R s) : FitsWidth k b R s :=
  ⟨v.rows,v.residues,by have := v.pitch;omega,Nat.le_trans v.size (Nat.sub_le _ _)⟩
theorem Mesh.narrow (v : Mesh k b R s) : FitsWidth k (b-4) R s :=
  ⟨v.rows,v.residues,by have := v.pitch;omega,v.size⟩

theorem Leg.ident (e : Leg) (r : e.role<2) (d s : Nat) :
    e.number d s/4=e.index ∧ e.number d s%4/2=e.role ∧ e.number d s/2=2*e.index+e.role := by
  unfold number;split <;>omega

theorem Leg.data (w : FitsWidth k d R s) (h : e.on k R) :
    e.number d s<4*k ∧ e.inlet d s<k*d ∧ e.endpt d s<k*d := by
  obtain ⟨u,t,_,i,j,x,y⟩ := h
  exact ⟨by unfold number;split <;>omega,bgrow i (w.place x),bgrow j (w.place y)⟩

theorem Leg.segment (w : FitsWidth k d R s) (h : e.on k R) :
    0<e.start k d s ∧ e.start k d s≤e.stop k d s ∧ e.stop k d s≤4*k*(k*d) ∧
    lane (k*d) (e.start k d s)=e.number d s ∧ lane (k*d) (e.stop k d s)=e.number d s ∧
    e.stop k d s-e.start k d s=norm (e.inlet d s) (e.endpt d s) := by
  obtain ⟨m,lo,hi⟩ := data w h
  have cap := Nat.le_trans (code_bounds (e.number d s) hi).2 (Nat.mul_le_mul_right _ m)
  refine ⟨Nat.succ_pos _,?_,cap,lane_code _ lo,lane_code _ hi,?_⟩
  all_goals
    simp only [start,stop,code,block,oriented,norm]
    by_cases step : e.inlet d s≤e.endpt d s
    · have eq : e.number d s%2=0 := by unfold number;rw [if_pos step];omega
      rw [if_pos eq,if_pos eq];omega
    have eq : e.number d s%2≠0 := by unfold number;rw [if_neg step];omega
    rw [if_neg eq,if_neg eq];omega

theorem leg_fleets (w : FitsWidth k d R s) {E : Nat → Leg}
    (ok : ∀ j, j<N → (E j).on k R) :
    Fleets (fun j => (E j).start k d s) (fun j => (E j).stop k d s) N (4*k) (k*d) := by
  refine ⟨w.pos,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,c,_⟩ := Leg.segment w (ok i hi)
    exact ⟨a,b,c⟩
  intro i hi
  obtain ⟨_,_,_,p,q,_⟩ := Leg.segment w (ok i hi)
  exact p.trans q.symm

theorem Leg.cross (w : FitsWidth k d R s) (h : e.on k R) :
    e.stop k d s-e.start k d s≤norm (e.inlet b s) (e.endpt b s) ∨ b<d := by
  by_cases small : d≤b
  · left
    rw [(segment w h).2.2.2.2.2]
    have one (i j u v : Nat) : norm (block d i u) (block d j v) ≤
        norm (block b i u) (block b j v) ∨ d≤u ∨ d≤v := by
      by_cases ux : d≤u
      · exact Or.inr (Or.inl ux)
      by_cases vx : d≤v
      · exact Or.inr (Or.inr vx)
      left
      by_cases eq : i=j
      · subst i;unfold norm block;omega
      have dd (r) : r*d+r*(b-d)=r*b := by rw [←Nat.mul_add,Nat.add_sub_of_le small]
      have dd1 := dd i
      have dd2 := dd j
      rcases Nat.lt_or_gt_of_ne eq with lt|gt
      · have a := bsep lt (Nat.lt_of_not_ge ux) v
        have e := Nat.mul_le_mul_right (b-d) (Nat.le_of_lt lt)
        have := Nat.zero_le (i*(b-d))
        have := Nat.mul_le_mul_left i small
        simp only [norm,block] at a ⊢
        omega
      have a := bsep gt (Nat.lt_of_not_ge vx) u
      have e := Nat.mul_le_mul_right (b-d) (Nat.le_of_lt gt)
      have := Nat.zero_le (i*(b-d))
      have := Nat.mul_le_mul_left j small
      simp only [norm,block] at a ⊢
      omega
    have u := w.place h.2.2.2.2.2.1
    have v := w.place h.2.2.2.2.2.2
    exact (one _ _ _ _).resolve_right (by omega)
  exact Or.inr (by omega)

#print axioms Leg.segment
#print axioms Leg.cross
end Rated
