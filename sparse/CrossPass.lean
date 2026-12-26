-- 从跨箱命中次数推出所有目标共用的覆盖计数。服务小段可以来自多个分离的时段。
import sparse.CrossTags
namespace RatedLine.Cross
open TimedDrain BinaryPrefix
variable {k L b i j c t m h x y u v a z r p q hi : Nat} {s : Strip k L b}
    {e : Spec} {d : Dest} {T : Table}

inductive Packs (s : Strip k L b) (e : Spec) (d : Dest) (T : Table) (hi a : Nat) :
    Nat → Nat → Prop where
  | start : Packs s e d T hi a a 0
  | delay {t u c : Nat} (prev : Packs s e d T hi a t c) (later : t≤u) :
      Packs s e d T hi a u c
  | append {t c w r : Nat} (prev : Packs s e d T hi a t c)
      (win : Window e 0 hi t r T) (enough : Plenty s e d t r w) :
      Packs s e d T hi a (t+r) (c+w)

theorem Packs.time (f : Packs s e d T hi a t c) : a≤t := by
  induction f <;> omega

theorem Packs.cover (f : Packs s e d T hi a t c)
    (tags : ∀ p, x≤p → p<y → y∈T p)
    (sufficient : ∀ t r u, Plenty s e d t r u → q*u≤supply e d x y t r) :
    Work e d hi x y a t (q*c) := by
  induction f with
  | start => rw [Nat.mul_zero];exact .start
  | delay _ later ih => exact ih.pad later
  | append _ win enough ih =>
    rw [Nat.mul_add]
    exact ih.join (Work.full win tags (sufficient _ _ _ enough))

theorem to_wall (f : Packs s e d T hi a t c) (tags : Dense T s h)
    (block : Block h x y) (yk : y≤k) :
    Work e d hi (s.wall x) (s.wall y) a t (x*((k-y)*c)) := by
  have gap' := gap block
  rw [←Nat.mul_assoc]
  apply f.cover (dense_wall tags block yk)
  intro t r u many
  rw [Nat.mul_assoc]
  exact wall_supply many (by omega) yk

theorem inner_supply (many : Plenty s e d a r c) (ik : i<k)
    (xp : s.wall i≤x) (yp : y≤s.wall (i+1)) (xy : x≤y) :
    i*((k-(i+1))*c)≤supply e d x y a r := by
  apply rect_supply many (Nat.le_succ i) ik _ xy
  intro u j ux yj jk t si dj _ _
  exact ⟨Nat.le_trans (Nat.le_of_lt si.2.2) (Nat.le_trans (s.weak ux (by omega)) xp),
    Nat.le_trans yp (Nat.le_trans (s.weak yj (by omega)) dj.2.1)⟩

theorem to_inner (f : Packs s e d T hi a t c) (tags : Dense T s h)
    (ik : i<k) (block : Block h x y)
    (inside : origin s i+y≤s.wall (i+1)) :
    Work e d hi (origin s i+x) (origin s i+y) a t (i*((k-(i+1))*c)) := by
  have gap' := gap block
  have num := origin_ok s ik
  rw [←Nat.mul_assoc]
  apply f.cover (dense_local tags ik block inside)
  intro t r u many
  rw [Nat.mul_assoc]
  exact inner_supply many ik (by omega) inside (by omega)

def layers (h : Nat) := 4*h+1

-- 低阶时间索引始终指向全局时刻。一个组的真实服务时刻表独立于具体终点。
structure Session (s : Strip k L b) (e : Spec) (d : Dest) (T : Table) (hi h c : Nat)
    (stamp : Nat → Nat) : Prop where
  tags : Dense T s h
  entry : ∀ j, j<hi → s.first≤d j → s.first≤e j
  first : stamp 0=hi
  full : ∀ t, t<layers h → Packs s e d T hi (stamp t) (stamp (t+1)) c

variable {stamp : Nat → Nat}
theorem Session.mono (w : Session s e d T hi h c stamp) (ij : i≤j) (jh : j≤layers h) :
    stamp i≤stamp j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq];omega
    exact Nat.le_trans (ih (by omega) (by omega)) (w.full j jh).time

theorem base (w : Session s e d T hi h c stamp) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) :
    Route e d L hi s.left (stamp 1) (s.wall 1) := by
  have f : s.left<s.first := by have := s.firstOK.1;rw [s.head] at this;omega
  have start := Route.start (d:=d) (s:=e) (L:=L) f w.entry
  have pack := w.full 0 (by unfold layers;omega)
  rw [w.first] at pack
  have job : Work e d hi s.first (s.wall 1) hi (stamp 1) ((k-1)*c) :=
    pack.cover (dense_first w.tags (by omega)) (fun _ _ _ h' => first_supply h' (by omega))
  have high := s.width 1 (by omega)
  rw [Nat.one_mul] at high
  have z := Nat.mul_le_mul_right c (show k-(i+1)≤k-1 by omega)
  exact .extend start (Nat.le_of_lt s.firstOK.2) (s.inRange (show 1<k by omega)).1 job (by omega)

theorem advance (w : Session s e d T hi h c stamp) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) (chain : Chain h x m) (xi : x≤i) (mh : m≤2*h) :
    Route e d L hi s.left (stamp (m+1)) (s.wall x) := by
  induction chain with
  | start => exact base w pos ik can ip
  | @next x y t _ block ih =>
    obtain ⟨xp,xy,ys⟩ := gap block
    have earlier := ih (by omega) (by omega)
    have th : t+1<layers h := by unfold layers;omega
    have high := s.width y (by omega)
    have nonneg := Nat.zero_le (y*b)
    have z := Nat.mul_le_mul_right c (show k-(i+1)≤k-y by omega)
    have big := enough (x:=x) (y:=y) pos xp ys (Nat.le_refl y) (Nat.le_trans can z)
    exact .extend earlier (s.weak (by omega) (by omega)) (s.inRange (by omega)).1
      (to_wall (w.full _ th) w.tags block (by omega)) (Nat.le_trans (by omega) big)

#print axioms advance

-- 在最后一个箱内，沿第二条二进制链走到任意一个精确终点。
theorem local_advance (w : Session s e d T hi h c stamp) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i)
    (begin : Route e d L hi s.left (stamp a) (s.wall i)) (ah : a≤2*h+1)
    (chain : Chain h x m) (inBox : origin s i+x<s.wall (i+1)) (mh : m≤2*h) :
    Route e d L hi s.left (stamp (a+m)) (origin s i+x) := by
  induction chain with
  | start => rw [origin_ok s ik,Nat.add_zero];exact begin
  | @next x y t _ block ih =>
    obtain ⟨_,xy,_⟩ := gap block
    have earlier := ih (by omega) (by omega)
    have th : a+t<layers h := by unfold layers;omega
    have high := s.width (i+1) ik
    have nonneg := Nat.zero_le ((i+1)*b)
    have upper : s.wall (i+1)≤L+1 := Nat.le_trans (s.weak ik (Nat.le_refl k)) s.endS
    have big := enough (x:=i) (y:=i+1) pos ip (by omega) (Nat.le_refl (i+1)) can
    rw [Nat.add_succ]
    exact .extend earlier (by omega) (by omega)
      (to_inner (w.full _ th) w.tags ik block (by omega)) (Nat.le_trans (by omega) big)

theorem finish (w : Session s e d T hi h c stamp) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) (kh : k≤2^h) (lh : L≤2^h)
    (ri : Region s i q) :
    ∃ t, t≤stamp (layers h) ∧ Route e d L hi s.left t q := by
  obtain ⟨m,mh,chain⟩ := binary h i ip (Nat.le_trans (Nat.le_of_lt ik) kh)
  have u := advance w pos ik can ip chain (Nat.le_refl _) mh
  have lower := ri.2.1
  have higher := ri.2.2
  have width : s.wall (i+1)≤L+1 := Nat.le_trans (s.weak ik (Nat.le_refl k)) s.endS
  have fromLeft := origin_ok s ik
  obtain ⟨r,rh,fine⟩ := binary h (q-origin s i) (by omega) (by omega)
  have solved := local_advance w pos ik can ip u (by omega) fine (by omega) rh
  rw [show origin s i+(q-origin s i)=q by omega] at solved
  exact ⟨_,w.mono (by unfold layers;omega) (Nat.le_refl _),solved⟩

theorem session_done (w : Session s e d T hi h c stamp) (pos : 0<b) (ik : i<k)
    (can : 6*b≤(k-(i+1))*c) (ip : 0<i) (kh : k≤2^h) (lh : L≤2^h)
    (ri : Region s i (d j)) (early : j<hi)
    {N stop : Nat} (ok : Intervals e d N L) (sep : SharedLine.Barrier e d N s.left)
    (ends : stamp (layers h)≤stop) (close : stop≤N) :
    d j≤atTime e d stop j := by
  obtain ⟨time,le,path⟩ := finish w pos ik can ip kh lh ri
  obtain ⟨_,st,out⟩ := reached ok sep path (by omega)
  have done := out j ⟨Nat.zero_le _,early,Nat.le_refl _⟩
  have z := stay (a:=time) (b:=stop-time) ok (by omega) (show j<time by omega)
  rw [show time+(stop-time)=stop by omega] at z
  exact Nat.le_trans done z

#print axioms session_done
end RatedLine.Cross
