-- SPDX-License-Identifier: MIT
-- 新角距旧角 t。所有旧牌先后离新角至少 t+1，前后各 t 步均不碰旧牌。
import PadFrame
open ClearRows Parking OptimalSearch Belt.Reversed
open OptimalSearch.Sliding.Hard (Filled advance)
namespace MDPad
set_option maxHeartbeats 1100000
variable {n t k N : Nat} {X Y : Normal n} {U V W : Normal (n+t)} {p : Pos}

theorem far (t : Nat) (s : Slot n p) : t+1≤Geo.md (corner (n+t)) (up t p) := by
  have a := s.1
  have b : p.1≠n ∨ p.2≠n := by
    by_cases h : p.1=(n:Int)
    · exact Or.inr (fun f => s.2 (Prod.ext h f))
    exact Or.inl h
  simp only [corner,up,InBoard,Geo.md] at *
  omega

theorem corner_only (a : InBoard n (down t p))
    (h : Geo.md (corner (n+t)) p≤t) : down t p=corner n := by
  apply Prod.ext <;> simp only [down,InBoard,Geo.md,corner] at * <;> omega

def Copy (X : Normal n) (U : Normal (n+t)) := ∀ i, U.1 (lift t i)=up t (X.1 i)

theorem before (ok : Filled n X) (b : X.2=corner n)
    (w : Walk (RealEdge (n+t)) (pad t X) k U) (small : k≤t) :
    Geo.md (corner (n+t)) U.2≤k ∧ Copy X U := by
  induction w with
  | root =>
    exact ⟨by simp [Geo.md,pad],pad_old t X⟩
  | @snoc k Y Z _ e ih =>
    obtain ⟨h,m⟩ := ih (by omega)
    have near := e.2.2.1
    have bound : Geo.md (corner (n+t)) Z.2≤k+1 := by
      unfold Geo.md at h ⊢
      unfold Adj at near
      omega
    refine ⟨bound,?_⟩
    intro i
    have diff : up t (X.1 i)≠Z.2 := by
      intro eq
      have g := far t (slot_orig ok b i)
      rw [eq] at g
      omega
    rw [e.2.2.2.1]
    simp only [scatter,m i,if_neg diff]

def foot (N k : Nat) : Pos := ((N:Int),(N:Int)-k)
def crawl (D : Normal N) : Nat → Normal N
  | 0 => D
  | k+1 => (scatter (crawl D k).1 (crawl D k).2 (foot N (k+1)),foot N (k+1))

theorem crawl_foot {D : Normal N} (b : D.2=corner N) (k : Nat) :
    (crawl D k).2=foot N k := by
  cases k
  · simpa [crawl,foot,corner] using b
  rfl

theorem crawl_ok {D : Normal N} (ok : Filled N D) (b : D.2=corner N) (small : k<N) :
    Walk (RealEdge N) D k (crawl D k) ∧ Filled N (crawl D k) := by
  induction k with
  | zero => exact ⟨.root,ok⟩
  | succ k ih =>
    obtain ⟨w,f⟩ := ih (by omega)
    have h := crawl_foot b k
    have fit : InBoard N (foot N (k+1)) := by simp only [InBoard,foot]; omega
    have adj : Adj (crawl D k).2 (foot N (k+1)) := by rw [h]; exact Or.inl ⟨rfl,Or.inr (by simp only [foot]; omega)⟩
    have diff : foot N (k+1)≠(crawl D k).2 := by
      rw [h]; intro eq; have e := congrArg Prod.snd eq; simp only [foot] at e; omega
    have e : RealEdge N (crawl D k) (crawl D (k+1)) :=
      ⟨f.1,fit,adj,rfl,f.2 _ fit diff⟩
    exact ⟨.snoc w e,advance f e⟩

def Tags (U V : Normal (n+t)) := ∀ j, ¬Regular n t j → U.1 j=V.1 j

theorem crawl_tags (X : Normal n) (t k : Nat) :
    Tags (n:=n) (t:=t) (crawl (pad t X) k) (crawl (rowGoal (n+t)) k) := by
  induction k with
  | zero => exact fun j h => pad_new h
  | succ k ih =>
    intro j h
    change scatter _ _ _ j=scatter _ _ _ j
    have a : (crawl (pad t X) k).2=foot (n+t) k := crawl_foot (D:=pad t X) rfl _
    have b : (crawl (rowGoal (n+t)) k).2=foot (n+t) k := crawl_foot (D:=rowGoal (n+t)) rfl _
    simp only [scatter,ih j h,a,b]

theorem arrival (t : Nat) (ok : Filled n X) (b : X.2=corner n) :
    let D := crawl (pad t X) t
    Walk (RealEdge (n+t)) (pad t X) t D ∧ Filled (n+t) D ∧ Copy X D ∧ D.2=up t X.2 := by
  have hn := ok.1.blank
  unfold InBoard at hn
  obtain ⟨w,f⟩ := crawl_ok (pad_full t ok b) rfl (show t<n+t by omega)
  refine ⟨w,f,(before ok b w (Nat.le_refl _)).2,?_⟩
  have d : (crawl (pad t X) t).2=foot (n+t) t := crawl_foot (D:=pad t X) rfl _
  rw [d,b]
  simp [foot,up,corner]

theorem carry (s : Copy X U) (b : U.2=up t X.2) (ok : Filled (n+t) U)
    (w : Walk (RealEdge n) X k Y) :
    ∃ V : Normal (n+t), Walk (RealEdge (n+t)) U k V ∧ Filled (n+t) V ∧
      Copy Y V ∧ V.2=up t Y.2 ∧ Tags (n:=n) (t:=t) V U := by
  induction w with
  | root => exact ⟨U,.root,ok,s,b,by intro _ _; rfl⟩
  | @snoc k A B _ e ih =>
    obtain ⟨V,p,good,l,r,o⟩ := ih
    obtain ⟨_,h,d,m,i,hit⟩ := e
    let Z : Normal (n+t) := (scatter V.1 V.2 (up t B.2),up t B.2)
    have lift_hit : V.1 (lift t i)=up t B.2 := by rw [l i,hit]
    have real : RealEdge (n+t) V Z :=
      ⟨good.1,up_inside _ h,by
        change Adj V.2 (up t B.2)
        rw [r]; simp only [Adj,up] at d ⊢; omega,rfl,_,lift_hit⟩
    refine ⟨Z,.snoc p real,advance good real,?_,rfl,?_⟩
    · intro j
      by_cases p' : A.1 j=B.2
      · simp [Z,scatter,l j,m,r,p']
      have sep : up t (A.1 j)≠up t B.2 := mt up_inj p'
      simp [Z,scatter,l j,m,p',sep]
    intro j a
    have ne : V.1 j ≠ up t B.2 := by
      intro eq
      have hit' := good.1.unique _ _ (eq.trans lift_hit.symm)
      rw [hit'] at a
      exact a (regular_lift _ _)
    simp only [Z,scatter,ne,if_neg]
    exact o j a

theorem extend (t : Nat) (ok : Filled n X) (b : X.2=corner n)
    (w : Walk (RealEdge n) X k (rowGoal n)) :
    Walk (RealEdge (n+t)) (pad t X) (k+2*t) (rowGoal (n+t)) := by
  have hn : 0<n := by have h := ok.1.blank; unfold InBoard at h; omega
  obtain ⟨p,f,c,e⟩ := arrival t ok b
  have g := arrival t (goal_full hn) rfl
  rw [pad_goal] at g
  obtain ⟨q,_,d,m⟩ := g
  obtain ⟨V,path,_,same,endpos,new⟩ := carry c e f w
  have final : V=crawl (rowGoal (n+t)) t := by
    refine Prod.ext ?_ (endpos.trans m.symm)
    funext j
    by_cases h : Regular n t j
    · obtain ⟨i,rfl⟩ : ∃ i, lift t i=j := ⟨_,old_of_regular h⟩
      exact (same i).trans (d i).symm
    exact (new j h).trans (crawl_tags X t t _ h)
  rw [final] at path
  rw [show k+2*t=t+k+t by omega]
  exact (p.join path).join (reverse_path q)

#print axioms before
#print axioms extend
end MDPad
