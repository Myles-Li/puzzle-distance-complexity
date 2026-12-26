-- 每种自由坐标取一个低位。高位由同宽的基本轮组成，允许把多个相邻基本轮合成不同长度的小段。
import sparse.CrossTransport
import sparse.TicketPlan
namespace Ticket.Fold
open SlideCore SharedGrid Freight MultiMatch
open SharedLine (total total_mono total_change total_reverse total_add total_mul total_const)
variable {k R G Z i j t x y r l M h K b s n P J Q N a u v c d : Nat}
    {T U : Tree M h} {src dst : Perm M} {q p : Stub}


structure Cuts (G Z : Nat) where
  start : Nat → Nat
  zero : start 0=0
  asc : ∀ i j, i≤j → start i≤start j
  last : start Z=G

variable (f : Cuts G Z)

theorem Cuts.exists_part (i : Nat) (ig : i<G) :
    ∃ t,t<Z ∧ f.start t≤i ∧ i<f.start (t+1) := by
  have lim : i<f.start Z := by rw [f.last];exact ig
  obtain ⟨u,h,pos⟩ := Freight.minimum id (show ∃ j,i<f.start j from ⟨_,lim⟩)
  have ub : u≤Z := pos _ lim
  cases u with
  | zero => rw [f.zero] at h;omega
  | succ t =>
    refine ⟨t,ub,?_,h⟩
    by_cases bad : i<f.start t
    · have : t+1≤t := pos _ bad;omega
    omega

noncomputable def Cuts.part (i : Nat) :=
  if e : i<G then (f.exists_part i e).choose else Z

theorem Cuts.inside (ig : i<G) :
    f.part i<Z ∧ f.start (f.part i)≤i ∧ i<f.start (f.part i+1) := by
  rw [part,dif_pos ig]
  exact (f.exists_part i ig).choose_spec

theorem Cuts.window (tz : t<Z) :
    f.part i=t ↔ f.start t≤i ∧ i<f.start (t+1) := by
  constructor
  · intro eq
    have good : i<G := by
      by_cases no : i<G
      · exact no
      rw [part,dif_neg no] at eq
      omega
    rw [←eq];exact (f.inside good).2
  rintro ⟨lo,hi⟩
  have high := f.asc (t+1) Z tz
  rw [f.last] at high
  have z := f.inside (show i<G by omega)
  by_cases lt : f.part i<t
  · have := f.asc _ _ (show f.part i+1≤t from lt);omega
  by_cases gt : t<f.part i
  · have := f.asc _ _ (show t+1≤f.part i from gt);omega
  omega

theorem Cuts.mono (ij : i≤j) : f.part i≤f.part j := by
  by_cases jg : j<G
  · have a := f.inside (Nat.lt_of_le_of_lt ij jg)
    have d := f.inside jg
    by_cases bad : f.part j<f.part i
    · have := f.asc _ _ (show f.part j+1≤f.part i from bad);omega
    omega
  rw [show f.part j=Z by rw [part,dif_neg jg]]
  by_cases ig : i<G
  · exact Nat.le_of_lt (f.inside ig).1
  rw [part,dif_neg ig];omega

def Cuts.tick (k R j : Nat) := f.start j*batch k R

theorem Cuts.tick_up (k R : Nat) : RatedLine.Cross.Asc (f.tick k R) :=
  fun _ _ e => Nat.mul_le_mul_right _ (f.asc _ _ e)
theorem Cuts.tick_zero (k R : Nat) : f.tick k R 0=0 := by rw [tick,f.zero,Nat.zero_mul]
theorem Cuts.tick_last (k R : Nat) : f.tick k R Z=live k R G := by rw [tick,f.last,live]

theorem Cuts.burst (g : Full k R G) (tz : t<Z) :
    f.part (decode k R i).burst=t ↔ f.tick k R t≤i ∧ i<f.tick k R (t+1) := by
  change f.part (i/batch k R)=t ↔ _
  rw [f.window tz,Nat.le_div_iff_mul_le g.batchPos,Nat.div_lt_iff_lt_mul g.batchPos]
  rfl

#print axioms Cuts.burst
end Ticket.Fold

