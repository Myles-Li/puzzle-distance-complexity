-- 跨期窗口可以中断，恢复时使用同一登记上界。所有命题直接以一维演练的实际坐标表述。
import sparse.RatedSupply
import sparse.CrossLedger
namespace RatedLine.Cross
open TimedDrain
open SharedLine (Step total total_mono total_add one_cell gap Barrier)
variable {s : Spec} {d : Dest} {N L a b c x y t r w q i j h v z u : Nat}

-- 从时刻 a 到 t 累计 w 次按登记优先级完整覆盖 [x,y]。其余事件可以任意穿插。
inductive Work (s : Spec) (d : Dest) (h x y a : Nat) : Nat → Nat → Prop where
  | start : Work s d h x y a a 0
  | skip {t w : Nat} (prev : Work s d h x y a t w) : Work s d h x y a (t+1) w
  | serve {t w : Nat} (prev : Work s d h x y a t w)
      (win : s.lo t=0 ∧ s.hi t=h)
      (tags : ∀ p, x≤p → p<y → y∈s.tags t p)
      (wide : s t≤x ∧ y≤d t) :
      Work s d h x y a (t+1) (w+1)

theorem Work.time (e : Work s d h x y a t w) : a≤t := by
  induction e <;> omega

theorem Work.pad (e : Work s d h x y a t w) (le : t≤u) : Work s d h x y a u w := by
  induction u with
  | zero => rwa [show 0=t by omega]
  | succ u ih =>
    by_cases k : t=u+1
    · rwa [←k]
    exact .skip (ih (by omega))

theorem Work.sub (e : Work s d h x y a t w) (le : q≤w) : Work s d h x y a t q := by
  induction e generalizing q with
  | start => rw [show q=0 by omega];exact .start
  | skip _ ih => exact .skip (ih le)
  | @serve t w _ win tags wide ih =>
    by_cases p : q=w+1
    · rw [p];exact .serve (ih (Nat.le_refl _)) win tags wide
    exact .skip (ih (by omega))

theorem Work.join (f : Work s d h x y a t w) (g : Work s d h x y t u v) :
    Work s d h x y a u (w+v) := by
  induction g with
  | start => exact f
  | skip _ ih => exact .skip ih
  | serve _ win tags wide ih => exact .serve ih win tags wide

theorem Work.full {tags : Table} (win : Window s 0 h a r tags)
    (mem : ∀ p, x≤p → p<y → y∈tags p)
    (wide : w≤supply s d x y a r) :
    Work s d h x y a (a+r) w := by
  apply Work.sub _ wide
  clear wide
  induction r with
  | zero => exact .start
  | succ r ih =>
    have p := ih (fun t l u => win t l (by omega))
    obtain ⟨lo,hi,tab⟩ := win (a+r) (by omega) (by omega)
    rw [Nat.add_succ,Nat.succ_eq_add_one]
    unfold supply
    rw [total]
    split
    · rename_i yes
      exact .serve p ⟨lo,hi⟩ (by rw [tab];exact mem) yes
    exact .skip p

theorem remaining (ok : Intervals s d N L) (yx : 1≤x)
    (ha : h≤a) (stop : t≤N)
    (cap : gap N d (atTime s d) a (y-1) ≤ c)
    (initial : ∀ j, marked d 0 h y j → x ≤ atTime s d a j)
    (served : Work s d h x y a t w) :
    ∀ p, x≤p → p<y → count N d (atTime s d) 0 h y t p ≤ c+(p-x)-w := by
  have st := real_step ok
  induction served with
  | start =>
    intro p _ py
    exact Nat.le_trans (count_le_gap py ha)
      (Nat.le_trans cap (Nat.le_add_right _ _))
  | @skip t w prev ih =>
    intro p xp py
    exact Nat.le_trans (keep st (Nat.le_trans ha prev.time) stop) (ih (by omega) _ xp py)
  | @serve t w prev win tags wide ih =>
    intro p xp py
    have ht := Nat.le_trans ha prev.time
    have sub := ih (by omega)
    have left := sub _ xp py
    by_cases some : ∃ j, marked d 0 h y j ∧ atTime s d t j=p
    · have fixed : Window s 0 h t 1 (s.tags t) := by
        intro i l u
        rw [show i=t by omega];exact ⟨win.1,win.2,rfl⟩
      have applyP := priority_of_highest ht (best_window ok stop fixed) tags
      have hit : through d (atTime s d) x y t=1 := by rw [through,newborn,if_pos wide]
      have make := applyP t (Nat.le_refl _) (by omega) hit p xp py some
      have := drop_at st ht stop make
      omega
    have up := keep (lo:=0) (x:=p) (b:=y) st ht stop
    have down := empty_at (N:=N) (by omega) some
    by_cases eq : p=x
    · subst p
      have lim := no_left (t:=t-a) st (by have := prev.time;omega) ha yx initial
      rw [show a+(t-a)=t by have := prev.time;omega] at lim
      omega
    have := sub (p-1) (by omega) (by omega)
    omega

#print axioms remaining

theorem cleared (ok : Intervals s d N L) (sep : Barrier s d N c) (cx : c<x)
    (xy : x≤y) (bound : y≤L) (ha : h≤a) (stop : t≤N)
    (initial : ∀ j, marked d 0 h y j → x ≤ atTime s d a j)
    (served : Work s d h x y a t w) (covers : 2*(y-c) ≤ w) :
    ∀ j, marked d 0 h y j → y ≤ atTime s d t j := by
  have pre := served.time
  intro j m
  by_cases done : y≤atTime s d t j
  · exact done
  have jn : j<N := by unfold marked at m;omega
  have cap := gap_above_barrier ok sep (show c≤y-1 by omega) (by omega) a (by omega)
  have high : count N d (atTime s d) 0 h y t (y-1) ≤ 0 := by
    by_cases same : x=y
    · subst x
      have z := no_left (t:=t-a) (real_step ok) (by omega) ha (by omega) initial
      rw [show a+(t-a)=t by omega] at z
      omega
    have p := remaining ok (by omega) ha stop cap initial served (y-1) (by omega) (by omega)
    omega
  have hit := Freight.value_below (F:=here d (atTime s d) 0 h y t (y-1)) j jn
  have yes : here d (atTime s d) 0 h y t (y-1) j=1 :=
    if_pos ⟨m,by omega⟩
  rw [yes] at hit
  unfold count at high
  omega

-- 一轮可以在相邻两段之间等待，每一段的覆盖次数也可来自互不连续的服务。
inductive Route (s : Spec) (d : Dest) (L h c : Nat) : Nat → Nat → Prop where
  | start {a : Nat} (above : c<a)
      (entry : ∀ j, j<h → a≤d j → a≤s j) : Route s d L h c h a
  | extend {x y a t w : Nat} (prev : Route s d L h c a x) (le : x≤y)
      (bound : y≤L) (work : Work s d h x y a t w) (budget : 2*(y-c)≤w) :
      Route s d L h c t y

theorem reached (ok : Intervals s d N L) (sep : Barrier s d N c)
    (path : Route s d L h c t z) (stop : t≤N) :
    c<z ∧ h≤t ∧ ∀ j, marked d 0 h z j → z ≤ atTime s d t j := by
  induction path with
  | start above entry =>
    refine ⟨above,Nat.le_refl _,?_⟩
    intro j m
    exact Nat.le_trans (entry j m.2.1 m.2.2) (no_retreat ok stop m.2.1)
  | @extend x y a t w _ xy bound work budget ih =>
    have at' := work.time
    obtain ⟨low,ha,old⟩ := ih (by omega)
    refine ⟨by omega,by omega,cleared ok sep low xy bound ha stop ?_ work budget⟩
    intro j m
    exact old j ⟨m.1,m.2.1,Nat.le_trans xy m.2.2⟩

#print axioms reached
end RatedLine.Cross
