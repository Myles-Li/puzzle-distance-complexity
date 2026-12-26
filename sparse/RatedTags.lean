-- 每个时段只有终止和注入点随线路几何改变。对所有线路、所有端点构造同一张短等级表。
import sparse.BinaryPrefix
import sparse.RatedFlush
namespace RatedLine
open BinaryPrefix TimedDrain
variable {k L b i j c t m h x y u v : Nat}

structure Strip (k L b : Nat) where
  left : Nat
  wall : Nat → Nat
  dest : Nat → Nat
  first : Nat
  head : wall 0=left+1
  endS : wall k≤L+1
  firstOK : wall 0≤first ∧ first<wall 1
  lastOK : ∀ j, j<k → wall j≤dest j ∧ dest j<wall (j+1)
  width : ∀ j, j≤k → wall j ≤ left+1+j*b

variable {s : Strip k L b}

theorem Strip.strict (s : Strip k L b) (e : i<j) (f : j≤k) : s.wall i < s.wall j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have p := s.lastOK j f
    by_cases u : i=j
    · subst i;omega
    have q := ih (by omega) (by omega)
    omega

theorem Strip.weak (s : Strip k L b) (e : i≤j) (f : j≤k) : s.wall i ≤ s.wall j := by
  by_cases q : i=j
  · rw [q];omega
  exact Nat.le_of_lt (s.strict (by omega) f)

theorem Strip.inRange (s : Strip k L b) (e : i<k) : s.wall i≤L ∧ s.dest i≤L := by
  have u := s.lastOK i e
  have v := s.weak (i:=i+1) e (Nat.le_refl k)
  have q := s.endS
  omega

def Region (s : Strip k L b) (j x : Nat) := j<k ∧ s.wall j≤x ∧ x<s.wall (j+1)

theorem locate (s : Strip k L b) (valid : i≤k) (start : s.wall i≤x) (finish : x<s.wall j) (e : j≤k) :
    ∃ q, i≤q ∧ q<j ∧ Region s q x := by
  induction j with
  | zero =>
    have a := s.weak (Nat.zero_le i)
    have := a valid;omega
  | succ j ih =>
    by_cases v : s.wall j≤x
    · have q : i≤j := by
        by_cases a : j+1≤i
        · have := s.weak a valid;omega
        omega
      exact ⟨j,q,by omega,e,v,finish⟩
    obtain ⟨q,l,h,w⟩ := ih (by omega) (by omega)
    exact ⟨q,l,by omega,w⟩

theorem unique_region (ri : Region s i x) (rj : Region s j x) : i=j := by
  unfold Region at ri rj
  by_cases a : i<j
  · have := s.weak (i:=i+1) a (Nat.le_of_lt rj.1);omega
  by_cases q : j<i
  · have := s.weak (i:=j+1) q (Nat.le_of_lt ri.1);omega
  omega

def shortTable (h : Nat) (s : Strip k L b) (q : Nat) :=
  s.dest q :: table (fun v => s.wall ((q/2^v+1)*2^v)) h

theorem shortLen (h : Nat) (s : Strip k L b) (q : Nat) :
    (shortTable h s q).length = h+2 := by rw [shortTable,List.length_cons,size]

theorem shortMem {q : Nat} (e : v≤h) (low : u*2^v≤q) (high : q<(u+1)*2^v) :
    s.wall ((u+1)*2^v) ∈ shortTable h s q := by
  have ep : 0<2^v := Nat.pow_pos (by omega)
  have a := (Nat.le_div_iff_mul_le ep).mpr low
  have z := (Nat.div_lt_iff_lt_mul ep).mpr high
  have eq : q/2^v=u := by omega
  have here := contains h (fun v => s.wall ((q/2^v+1)*2^v)) v e
  dsimp only at here
  rw [eq] at here
  exact List.mem_cons.mpr (Or.inr here)

def Arranged (t : Table) (s : Strip k L b) (h : Nat) :=
  ∀ x i, Region s i x → t x=shortTable h s i

structure System (m k L b : Nat) where
  line : Nat → Strip k L b
  apart : ∀ a c, a<m → c<m → a<c → (line a).wall k≤(line c).wall 0

def Member (g : System m k L b) (x : Nat) (p : Nat × Nat) :=
  p.1<m ∧ Region (g.line p.1) p.2 x

theorem one_line (g : System m k L b) {a c : Nat} (ra : Member g x (a,i))
    (rc : Member g x (c,j)) : a=c := by
  have ha : a<m := ra.1
  have hc : c<m := rc.1
  have full {p i : Nat} (r : Member g x (p,i)) :
      (g.line p).wall 0≤x ∧ x<(g.line p).wall k := by
    have v : Region (g.line p) i x := r.2
    exact ⟨Nat.le_trans ((g.line p).weak (Nat.zero_le i) (Nat.le_of_lt v.1)) v.2.1,
      Nat.lt_of_lt_of_le v.2.2 ((g.line p).weak v.1 (Nat.le_refl _))⟩
  have u := full ra
  have v := full rc
  by_cases low : a<c
  · have := g.apart a c ha hc low;omega
  by_cases high : c<a
  · have := g.apart c a hc ha high;omega
  omega

theorem generate (g : System m k L b) (h : Nat) :
    ∃ t : Table, (∀ x, (t x).length≤h+2) ∧ ∀ a, a<m → Arranged t (g.line a) h := by
  let _ := Classical.propDecidable
  let t := fun x => if e : ∃ p, Member g x p then
    shortTable h (g.line e.choose.1) e.choose.2 else []
  refine ⟨t,?_,?_⟩
  · intro x
    dsimp only [t]
    split <;> simp [shortLen]
  intro a ha x i r
  have e : ∃ p, Member g x p := ⟨(a,i),ha,r⟩
  have k : Member g x (e.choose.1,e.choose.2) := e.choose_spec
  have q := one_line g k (show Member g x (a,i) from ⟨ha,r⟩)
  have w : Region (g.line e.choose.1) e.choose.2 x := k.2
  rw [q] at w
  dsimp only [t]
  rw [dif_pos e,q,unique_region w r]

#print axioms generate
end RatedLine
