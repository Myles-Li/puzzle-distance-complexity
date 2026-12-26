-- 每个大箱预留局部备用格。微箱优先使用自己的长方形，缺额再从全箱取，完全无需 Hall 条件。
import sparse.FrameGuard
namespace Rated
open SlideCore SharedGrid Freight
variable {k b R s Q i j x y a d N M : Nat} {p : Cell} {F : Nat → Cell}

def MarkFree (s : Nat) (p : Cell) := 24≤p.1%s ∨ 24≤p.2%s
def Reserve (R : Nat) := (R+1)*24
def address (s x : Nat) := block s (x/24) (x%24)
def banned (R s i : Nat) :=
  let y := square (Reserve R) i
  (address s y.1,address s y.2)

theorem marked_axis (ps : 24≤s) (xS : x<(R+1)*s) (small : x%s<24) :
    ∃ a, a<Reserve R ∧ address s a=x := by
  have e := (Nat.div_lt_iff_lt_mul (show 0<s by omega)).mpr xS
  refine ⟨block 24 (x/s) (x%s),bgrow e small,?_⟩
  rw [address,bdiv small,bmod small,bmake]

theorem marked (ps : 24≤s) (fits : d≤(R+1)*s) (hp : inside d p) (no : ¬MarkFree s p) :
    Covers (Reserve R*Reserve R) (banned R s) p := by
  unfold MarkFree at no
  obtain ⟨i,hi,ei⟩ := marked_axis ps (Nat.lt_of_lt_of_le hp.1 fits) (by omega)
  obtain ⟨j,hj,ej⟩ := marked_axis ps (Nat.lt_of_lt_of_le hp.2 fits) (by omega)
  obtain ⟨q,bnd,eq⟩ := square_hit (show inside (Reserve R) (i,j) from ⟨hi,hj⟩)
  refine ⟨q,bnd,?_⟩
  simp only [banned,eq,ei,ej]

theorem local_spare (ps : 24≤s) (fits : d≤(R+1)*s)
    (room : N+Reserve R*Reserve R<d*d) (F : Nat → Cell) :
    ∃ p, inside d p ∧ MarkFree s p ∧ ¬Covers N F p := by
  obtain ⟨p,hp,off⟩ := fresh room (fun i => if i<N then F i else banned R s (i-N))
  refine ⟨p,hp,?_,?_⟩
  · apply Classical.byContradiction
    intro no
    obtain ⟨i,hi,e⟩ := marked ps fits hp no
    exact off ⟨N+i,by omega,by simp only [if_neg (show ¬N+i<N by omega),Nat.add_sub_cancel_left,e]⟩
  rintro ⟨i,hi,e⟩
  exact off ⟨i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),by simp only [if_pos hi,e]⟩

theorem local_extend (ps : 24≤s) (fits : d≤(R+1)*s)
    (room : M+Reserve R*Reserve R≤d*d) (le : N≤M)
    (ok : ExactShift.Good d N F) (av : ∀ i, i<N → MarkFree s (F i)) :
    ∃ G, ExactShift.Good d M G ∧ (∀ i, i<M → MarkFree s (G i)) ∧ ∀ i, i<N → G i=F i := by
  generalize eq : M-N=m
  induction m generalizing N F with
  | zero =>
    have e : N=M := by omega
    subst N;exact ⟨F,ok,av,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨p,hp,good,no⟩ := local_spare ps fits (by omega : N+Reserve R*Reserve R<d*d) F
    obtain ⟨G,valid,fresh,old⟩ := ih (by omega) (ok.extend hp no) (push_all av good) (by omega)
    exact ⟨G,valid,fresh,fun i hi => (old i (by omega)).trans (push_old hi)⟩

def nearCap (s : Nat) := (s-24)*s
def native (R s i : Nat) :=
  let a := square R (i%(R*R))
  let j := square s (i/(R*R))
  (block s a.1 (24+j.1),block s a.2 j.2)

theorem native_info (ps : 24≤s) (pr : 0<R) (hi : i<nearCap s*(R*R)) :
    let p := native R s i
    inside (R*s) p ∧ MarkFree s p ∧
    block (R*R) (block s (p.1%s-24) (p.2%s)) (block R (p.1/s) (p.2/s))=i := by
  have u := square_inside (Nat.mod_lt i (Nat.mul_pos pr pr))
  have z : i/(R*R)<(s-24)*s := (Nat.div_lt_iff_lt_mul (Nat.mul_pos pr pr)).mpr hi
  have h : 24+(i/(R*R))/s<s := by
    have := (Nat.div_lt_iff_lt_mul (by omega : 0<s)).mpr z;omega
  have e := Nat.mod_lt (i/(R*R)) (by omega : 0<s)
  dsimp only [native,square]
  refine ⟨⟨bgrow u.1 h,bgrow u.2 e⟩,Or.inl ?_,?_⟩
  · rw [bmod h];exact Nat.le_add_right _ _
  rw [bmod h,bmod e,bdiv h,bdiv e,Nat.add_sub_cancel_left,bmake,bmake,bmake]

theorem native_ok (ps : 24≤s) (pr : 0<R) (fit : R*s≤d) (le : N≤nearCap s*(R*R)) :
    ExactShift.Good d N (native R s) ∧ ∀ i, i<N → MarkFree s (native R s i) := by
  have yes (i) (hi : i<N) := native_info ps pr (Nat.lt_of_lt_of_le hi le)
  refine ⟨⟨?_,?_⟩,fun i hi => (yes _ hi).2.1⟩
  · intro i hi
    have q := (yes _ hi).1
    exact ⟨Nat.lt_of_lt_of_le q.1 fit,Nat.lt_of_lt_of_le q.2 fit⟩
  intro i j hi hj eq
  have x := (yes _ hi).2.2
  rw [eq] at x
  exact x.symm.trans (yes _ hj).2.2

structure Pool (d R s Q : Nat) where
  get : Nat → Cell
  valid : ExactShift.Good d (Q*(R*R)) get
  free : ∀ i, i<Q*(R*R) → MarkFree s (get i)
  near : ∀ i, i<min Q (nearCap s)*(R*R) → get i=native R s i

theorem pool_exists (ps : 24≤s) (pr : 0<R) (fit : R*s≤d) (cover : d≤(R+1)*s)
    (room : Q*(R*R)+Reserve R*Reserve R≤d*d) : Nonempty (Pool d R s Q) := by
  have high := Nat.mul_le_mul_right (R*R) (Nat.min_le_right Q (nearCap s))
  obtain ⟨ok,av⟩ := native_ok ps pr fit high
  obtain ⟨G,g,f,p⟩ := local_extend ps cover room
    (Nat.mul_le_mul_right (R*R) (Nat.min_le_left _ _)) ok av
  exact ⟨G,g,f,p⟩

#print axioms pool_exists
end Rated
