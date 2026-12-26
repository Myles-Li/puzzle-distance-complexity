-- 一套共用实体格的统一编号，便于按段换线。横向槽倒读，竖向槽正读。
import sparse.BatchFinal
import sparse.ExactLocal
namespace Rated
open SlideCore SharedLine.Spot RatedLine TimedDrain Freight
open SharedLine (Spot total total_change total_mono total_const total_add)
variable {n N L H V i j t : Nat} {x y : Spot} {f g : Nat → Cell} {u v : Cell}
    {safe : Cell → Prop}

def supportSize (N H V : Nat) := N+1+H+V

def hIx (N : Nat) : Spot → Nat
  | slot i => N-i
  | wire j => N+j

def vIx (N H : Nat) : Spot → Nat
  | slot i => i
  | wire j => N+H+j

def flats (N H : Nat) (f : Nat → Cell) (hfee vfee : Rate) (bend : Nat) : Stage :=
  ⟨fun x => f (hIx N x),fun x => f (vIx N H x),f,hfee,vfee,bend⟩

theorem hvalid (p : Valid N H x) : hIx N x < supportSize N H V := by
  cases x <;> simp only [hIx,Valid,supportSize] at p ⊢ <;>omega
theorem vvalid (p : Valid N V x) : vIx N H x < supportSize N H V := by
  cases x <;> simp only [vIx,Valid,supportSize] at p ⊢ <;>omega
theorem hone (p : Valid N H x) (q : Valid N H y) (e : hIx N x=hIx N y) : x=y := by
  cases x <;> cases y <;> simp only [hIx,Valid,Spot.slot.injEq,Spot.wire.injEq] at p q e ⊢ <;> omega
theorem vone (p : Valid N V x) (q : Valid N V y) (e : vIx N H x=vIx N H y) : x=y := by
  cases x <;> cases y <;> simp only [vIx,Valid,Spot.slot.injEq,Spot.wire.injEq] at p q e ⊢ <;> omega
theorem common_ix (p : Valid N H x) (q : Valid N V y) (e : hIx N x=vIx N H y) :
    ∃ i j, x=slot i ∧ y=slot j ∧ i+j=N := by
  cases x <;> cases y <;> simp only [hIx,vIx,Valid] at p q e
  all_goals first | omega | exact ⟨_,_,rfl,rfl,by omega⟩

structure Frame (n N H V : Nat) (safe : Cell → Prop) (f : Nat → Cell) : Prop where
  good : ExactShift.Good n (supportSize N H V) f
  free : ∀ i, i<supportSize N H V → safe (f i)

variable {sh sv : Spec} {dh dv : Dest} {Sh Sv Rh Rv : Rate} {bend price pitch step bend' : Nat}

def Operation (n N L : Nat) (S : Rate) (safe : Cell → Prop) (s : Spec) (d : Dest) (m : Map) :=
  Intervals s d N L ∧
  (∀ t, t<N → SlideNet.Aux n safe (m (slot t)) (m (wire (d t))) (S t t)) ∧
  (∀ t i, t<N → s t≤i → i<d t → dist (m (wire (i+1))) (m (wire i)) ≠ 1 →
    SlideNet.Aux n safe (m (wire (i+1))) (m (wire i)) 10) ∧
  (∀ t i q, t<N → s t≤i → i<d t → q<t → d q=i →
    SlideNet.Aux3 n safe (m (wire (i+1))) (m (wire i)) (m (slot q)) (S t q))

theorem Frame.goodStage (r : Frame n N H V safe f) (ht : t<N)
    (hor : Operation n N H Sh safe sh dh (fun x => f (hIx N x)))
    (ver : Operation n N V Sv safe sv dv (fun x => f (vIx N H x)))
    (elbow : SlideNet.Aux n safe (f (N+H+sv t)) (f (N+sh (N-1-t))) bend) :
    Good n N H V safe sh dh sv dv t (flats N H f Sh Sv bend) := by
  refine ⟨⟨hor.1,fun _ h => r.good.valid _ (hvalid h),fun _ h => r.free _ (hvalid h),
    fun _ _ h k eq => hone h k (r.good.inj _ _ (hvalid h) (hvalid k) eq),
    hor.2.1,hor.2.2.1,hor.2.2.2⟩,
    ⟨ver.1,fun _ h => r.good.valid _ (vvalid h),fun _ h => r.free _ (vvalid h),
    fun _ _ h k eq => vone h k (r.good.inj _ _ (vvalid h) (vvalid k) eq),
    ver.2.1,ver.2.2.1,ver.2.2.2⟩,
    fun _ _ h k eq => common_ix h k (r.good.inj _ _ (hvalid h) (vvalid k) eq),fun _ => rfl,?_,?_⟩
  · intro a eq
    change f (t+1)=f (N-a)
    rw [show t+1=N-a by omega]
  intro a eq
  rw [show a=N-1-t by omega]
  exact elbow

theorem Frame.switch (p : Frame n N H V safe f) (q : Frame n N H V safe g) (le : t≤N)
    (hu : inside n u) (hv : inside n v) (nu : ¬safe u) (nv : ¬safe v) (uv : u≠v)
    (cost : 4000000*(2*ExactShift.cost (supportSize N H V) f g + n*n) ≤ price) :
    change n N H V t (flats N H f Sh Sv bend) (flats N H g Rh Rv bend') price := by
  obtain ⟨A,reg,go,bill⟩ := ExactShift.fill p.good q.good
  have du (j) (hj : j<supportSize N H V) : g j≠u := fun e => nu (e ▸ q.free j hj)
  have dv (j) (hj : j<supportSize N H V) : g j≠v := fun e => nv (e ▸ q.free j hj)
  have th : t<supportSize N H V := by unfold supportSize;omega
  refine Or.inr ⟨A,u,v,reg,go _ th,hu,hv,du _ th,dv _ th,uv,?_,?_,?_⟩
  · omega
  · intro x h
    exact ⟨go _ (hvalid h),du _ (hvalid h),dv _ (hvalid h)⟩
  intro x h
  exact ⟨go _ (vvalid h),du _ (vvalid h),dv _ (vvalid h)⟩

theorem frame_cost (slots : ∀ j, j≤N → dist (f j) (g j) ≤ pitch)
    (lines : ∀ j, N<j → j≤N+H+V → dist (f j) (g j) ≤ step) :
    ExactShift.cost (supportSize N H V) f g ≤ (N+1)*pitch + (H+V)*step := by
  rw [ExactShift.cost,supportSize,Nat.add_assoc (N+1),prefix_total,
    ←total_const (N+1) pitch,←total_const (H+V) step]
  exact Nat.add_le_add (total_mono _ (fun i h => slots i (by omega)))
    (total_mono _ (fun i h => lines _ (by omega) (by omega)))

#print axioms Frame.goodStage
#print axioms Frame.switch
#print axioms frame_cost
end Rated
