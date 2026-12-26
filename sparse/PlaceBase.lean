-- 预排与收尾：补齐缺口、定义每个小箱的空格锚点与局部偶性备用格。
import sparse.BoxAux
import models.TourStep

namespace LocalPlacement
open SlideCore SlideNet SharedLine SharedGrid Freight
abbrev Seq := Nat → Cell
variable {n k N M i j : Nat} {f g : Seq} {x y b : Cell}

def allowed (n k : Nat) (b p : Cell) := inside n p ∧ Safe k p ∧ p ≠ b

theorem range_ok (h : Homes n k N b f) (hi : i < N) :
    allowed n k b (f i) := ⟨h.inside i hi,h.safe i hi,h.full i hi⟩

theorem extend_homes (h : Homes n k N b f)
    (ok : allowed n k b x) (fresh : ¬ Covers N f x) :
    Homes n k (N+1) b (push N f x) := by
  have all := push_all (fun i hi => range_ok h hi) ok
  exact ⟨fun i hi => (all i hi).1,fun i hi => (all i hi).2.1,fun i hi => (all i hi).2.2,
    push_sep h.distinct fresh⟩

theorem complete_ind (h : Homes n k N b f) (l : N+M=n*n) :
    ∃ m F, N ≤ m ∧ Homes n k m b F ∧ (∀ i, i < N → F i = f i) ∧
      ∀ p, allowed n k b p → Covers m F p := by
  induction M generalizing N f with
  | zero =>
    exact ⟨N,f,Nat.le_refl _,h,fun _ _ => rfl,fun _ ok =>
      full h.distinct h.inside (by omega) ok.1⟩
  | succ M ih =>
    by_cases done : ∀ p, allowed n k b p → Covers N f p
    · exact ⟨N,f,Nat.le_refl _,h,fun _ _ => rfl,done⟩
    have absent : ∃ p, allowed n k b p ∧ ¬ Covers N f p := by
      apply Classical.byContradiction
      intro no
      exact done (fun p ok => Classical.byContradiction (fun fresh => no ⟨p,ok,fresh⟩))
    obtain ⟨p,ok,new⟩ := absent
    obtain ⟨m,F,le,H,old,all⟩ := ih (extend_homes h ok new) (by omega)
    exact ⟨m,F,by omega,H,fun i hi => (old i (by omega)).trans (push_old hi),all⟩

def travel (f g : Seq) (N : Nat) := total N (fun i => dist (f i) (g i))

theorem travel_extension {F G : Seq} (h : Homes n k M b F) (u : Homes n k M b G)
    (le : N ≤ M) (old : ∀ i, i < N → F i=f i) (og : ∀ i, i < N → G i=g i) :
    travel F G M ≤ travel f g N + 2*n*(M-N) := by
  induction M with
  | zero =>
    have t : N = 0 := by omega
    subst N
    simp [travel,total]
  | succ M ih =>
    by_cases eq : N = M+1
    · subst N
      have e : travel F G (M+1) = travel f g (M+1) := by
        apply total_change
        intro i hi
        rw [old i hi,og i hi]
      rw [e]; exact Nat.le_add_right _ _
    have prev {x : Seq} (a : Homes n k (M+1) b x) : Homes n k M b x :=
      ⟨fun i hi => a.inside i (by omega),fun i hi => a.safe i (by omega),
       fun i hi => a.full i (by omega),fun i j hi hj => a.distinct i j (by omega) (by omega)⟩
    have z := ih (prev h) (prev u) (by omega)
    have high := dist_cap (h.inside M (by omega)) (u.inside M (by omega))
    rw [show travel F G (M+1)=travel F G M + dist (F M) (G M) from rfl,
        show M+1-N=M-N+1 from by omega,Nat.mul_succ]
    omega

theorem complete (h : Homes n k N b f) (u : Homes n k N b g) :
    ∃ M F G, N ≤ M ∧ Homes n k M b F ∧ Homes n k M b G ∧
      (∀ i, i < N → F i = f i) ∧ (∀ i, i < N → G i = g i) ∧
      (∀ p, allowed n k b p → Covers M G p) ∧
      travel F G M ≤ travel f g N + 2*n*(n*n-N) := by
  have m := bounded h.distinct h.inside
  obtain ⟨M,F,le,fh,fo,all⟩ := complete_ind h (show N+(n*n-N)=n*n by omega)
  obtain ⟨L,G,_,gh,go,full⟩ := complete_ind u (show N+(n*n-N)=n*n by omega)
  have l := inc_card fh.distinct (fun i hi => full _ (range_ok fh hi))
  have r := inc_card gh.distinct (fun i hi => all _ (range_ok gh hi))
  have eq : L = M := by omega
  subst L
  have upper := bounded fh.distinct fh.inside
  exact ⟨M,F,G,le,fh,gh,fo,go,full,Nat.le_trans (travel_extension fh gh le fo go)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega : M-N ≤ n*n-N)) _)⟩

structure Width (n k : Nat) : Prop where
  low : 13 ≤ k
  lo : k*k ≤ n
  hi : n < (k+1)*(k+1)

def edge (k t : Nat) := min (t/k) (k-1)
def refuge (k : Nat) (p : Cell) (d : Nat) :=
  (block k (edge k p.1) 0,block k (edge k p.2) d)

def anchor (k : Nat) (p : Cell) := refuge k p 2

-- 安全位置加上专用锚点。每一步附带对调的两格末坐标余数只取 0,1。
def free (k : Nat) (p : Cell) := Safe k p ∨ p.2%k=2

theorem zone (w : Width n k) {t : Nat} (ht : t < n) {d : Nat} (hd : d ≤ 2) :
    block k (edge k t) d < n ∧ block k (edge k t) d ≤ t + 2 ∧
      t ≤ block k (edge k t) d + 3*k := by
  have hk := w.low
  have hl := w.lo
  have hh := w.hi
  rw [Nat.succ_mul,Nat.mul_succ] at hh
  have high := bgrow (show edge k t < k from by unfold edge;omega) (show d < k by omega)
  refine ⟨Nat.lt_of_lt_of_le high hl,?_⟩
  by_cases ok : t/k ≤ k-1
  · rw [edge,Nat.min_eq_left ok]
    have u := bmake t k
    have v := Nat.mod_lt t (show 0 < k by omega)
    unfold block at u ⊢
    omega
  · rw [edge,Nat.min_eq_right (by omega)]
    have u := Nat.succ_mul (k-1) k
    rw [show (k-1).succ = k from by omega] at u
    have v : k*k ≤ t := by
      by_cases m : t < k*k
      · have := axis m hk
        omega
      omega
    unfold block
    omega

theorem refuge_ok (w : Width n k) (h : inside n x) {d : Nat} (hd : d ≤ 2) :
    inside n (refuge k x d) ∧ dist x (refuge k x d) ≤ 6*k := by
  have a := zone w h.1 (show 0 ≤ 2 by omega)
  have c := zone w h.2 hd
  refine ⟨⟨a.1,c.1⟩,?_⟩
  have := w.low
  simp only [dist,refuge];omega

theorem refuge_not (w : Width n k) (x : Cell) {d : Nat} (hd : d ≤ 2) :
    ¬ Safe k (refuge k x d) := by
  have hk := w.low
  intro yes
  simp only [Safe,Core,stripe,refuge,bmod (show 0 < k by omega),bmod (show d < k by omega)] at yes
  simp at yes
  omega

theorem anchor_ok (w : Width n k) (h : inside n x) :
    inside n (anchor k x) ∧ free k (anchor k x) ∧ dist x (anchor k x) ≤ 6*k := by
  have a := refuge_ok w h (Nat.le_refl 2)
  have := w.low
  exact ⟨a.1,Or.inr (bmod (by omega : 2 < k) _),a.2⟩

theorem not_free (w : Width n k) (x : Cell) {d : Nat} (hd : d < 2) :
    ¬ free k (refuge k x d) := by
  have hk := w.low
  intro h
  rcases h with yes|mod
  · exact refuge_not w x (by omega) yes
  simp only [refuge,bmod (by omega : d < k)] at mod
  omega

theorem radius (w : Width n k) (_hx : inside n x) (D : Nat) (hD : 6*k ≤ D) :
    ∃ o z, fits n o z z ∧ z ≤ 2*D+1 ∧
      ∀ y, inside n y → dist x y ≤ D → within o z z y := by
  have hk := w.low
  by_cases size : 2*D+1 ≤ n
  · exact ⟨_,_,frame_fits (by omega) size x,Nat.le_refl _,fun _ => frame_in size⟩
  have a := Nat.mul_le_mul_right k hk
  have lo := w.lo
  refine ⟨(0,0),n,?_,by omega,?_⟩
  · simp only [fits];omega
  · intro y iy _
    simp only [within]
    unfold inside at iy
    omega

theorem backup (w : Width n k) (hx : inside n x) (hy : inside n y) :
    Aux n (free k) x y (4*(dist x y+6*k)+2) := by
  let D := dist x y + 6*k
  obtain ⟨o,z,fit,size,around⟩ := radius w hx D (by dsimp only [D];omega)
  have a := refuge_ok w hx (by omega : 0 ≤ 2)
  have b := refuge_ok w hx (by omega : 1 ≤ 2)
  refine ⟨o,z,z,refuge k x 0,refuge k x 1,fit,by dsimp only [D] at size;omega,
    around _ hx (by simp [dist]),around _ hy (by dsimp only [D];omega),
    around _ a.1 (by dsimp only [D];omega),around _ b.1 (by dsimp only [D];omega),
    not_free w x (by omega),not_free w x (by omega),?_⟩
  intro eq
  have col := congrArg Prod.snd eq
  simp [refuge,block] at col
  omega

def toll (k : Nat) (x y : Cell) := dist x y + 9*k

theorem jump_here (w : Width n k) (hx : inside n x) (hy : inside n y)
    (sx : free k x) (sy : free k y) (A : Board) :
    ∃ B, Run n A B x y (12000*toll k x y) ∧ Clean (free k) (swap x y A) B := by
  by_cases eq : x=y
  · subst y
    refine ⟨A,.stop hx,?_⟩
    intro p _
    by_cases e : p=x
    · subst p;rw [sw_self]
    · rw [sw_fixed _ e e]
  obtain ⟨B,r,ok⟩ := local_jump local_transport.1 sx sy eq (backup w hx hy) A
  have := w.low
  exact ⟨B,r.weaken (by unfold toll;omega),ok⟩

end LocalPlacement

