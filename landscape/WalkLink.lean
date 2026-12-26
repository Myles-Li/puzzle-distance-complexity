/-
SPDX-License-Identifier: MIT
把零起点、按格存编号的相邻滑步 Run 翻译为一起点、按编号存坐标的 RealEdge 路。
先证明满盘保持和逐步模拟，再使用局部双换位与带补偿的空格跳转。
-/
import Start
import EndpointKey
import LocalTransport
open ClearRows Parking
namespace OptimalSearch.Sliding.Hard
set_option maxHeartbeats 1200000
variable {T : Type} {n k : Nat} {a b c d z : Pos} {x y : Box T}

def swap (a b z : Pos) : Pos := if z=a then b else if z=b then a else z

theorem swap_comm (a b z : Pos) : swap a b z=swap b a z := by
  unfold swap; split <;> split <;> simp_all

theorem swap_twice (a b z : Pos) : swap a b (swap a b z)=z := by
  by_cases ha : z=a
  · subst z; by_cases e : b=a <;> simp [swap,e]
  by_cases hb : z=b
  · subst z; simp [swap,ha]
  simp [swap,ha,hb]

theorem swap_valid (ha : InBoard n a) (hb : InBoard n b) (hz : InBoard n z) :
    InBoard n (swap a b z) := by
  unfold swap; split <;> first | assumption | split <;> assumption

def image (f : Pos → Pos) (x : Box T) : Box T := (fun i => f (x.1 i),f x.2)

def Filled (n : Nat) (x : Box T) :=
  Proper n x.1 x.2 ∧ ∀ z, InBoard n z → z≠x.2 → ∃ i, x.1 i=z

theorem start_filled (hn : 1≤n) : Filled n (start n) :=
  ⟨start_ok hn,fun z ok ne => ⟨⟨z,ok,ne⟩,rfl⟩⟩

def Arrive (n : Nat) (x y : Box T) :=
  Filled n y ∧ ∃ k, Walk (RealEdge n) x k y

theorem arrive_refl (hx : Filled n x) : Arrive n x x := ⟨hx,0,.root⟩

theorem Arrive.join {u : Box T} (xy : Arrive n x y) (yu : Arrive n y u) :
    Arrive n x u := by
  obtain ⟨_,k,p⟩ := xy
  obtain ⟨e,j,q⟩ := yu
  exact ⟨e,_,p.join q⟩

theorem advance (hx : Filled n x) (e : RealEdge n x y) : Filled n y := by
  obtain ⟨i,hit⟩ := e.2.2.2.2
  refine ⟨(edge_rev e).1,?_⟩
  intro z hz ne
  by_cases old : z=x.2
  · exact ⟨i,by simp [e.2.2.2.1,scatter,hit,old]⟩
  obtain ⟨j,here⟩ := hx.2 _ hz old
  exact ⟨j,by simp [e.2.2.2.1,scatter,here,ne]⟩

def cell (z : Pos) : SlideCore.Cell := ((z.1-1).toNat,(z.2-1).toNat)
def pos (z : SlideCore.Cell) : Pos := ((z.1:Int)+1,(z.2:Int)+1)

theorem pos_cell (h : InBoard n z) : pos (cell z)=z := by
  unfold InBoard at h
  have r := Int.toNat_of_nonneg (show 0≤z.1-1 by omega)
  have c := Int.toNat_of_nonneg (show 0≤z.2-1 by omega)
  apply Prod.ext <;> simp only [pos,cell] <;> omega

theorem cell_pos (z : SlideCore.Cell) : cell (pos z)=z := by simp [cell,pos]

theorem cell_inj (ha : InBoard n a) (hb : InBoard n b) (e : cell a=cell b) : a=b := by
  have := congrArg pos e
  rwa [pos_cell ha,pos_cell hb] at this

theorem pos_ok {s : SlideCore.Cell} (h : SlideCore.inside n s) : InBoard n (pos s) := by
  unfold SlideCore.inside at h
  simp only [InBoard,pos]; omega

theorem cell_ok (h : InBoard n z) : SlideCore.within (0,0) n n (cell z) := by
  unfold InBoard at h
  have r := Int.toNat_of_nonneg (show 0≤z.1-1 by omega)
  have c := Int.toNat_of_nonneg (show 0≤z.2-1 by omega)
  simp only [SlideCore.within,cell]; omega

theorem cell_ne (ha : InBoard n a) (hb : InBoard n b) (ne : a≠b) : cell a≠cell b :=
  fun e => ne (cell_inj ha hb e)

theorem cell_swap (ha : InBoard n a) (hb : InBoard n b) (hz : InBoard n z) :
    cell (swap a b z) = SlideCore.exchange (cell a) (cell b) (cell z) := by
  by_cases e : z=a
  · simp [swap,SlideCore.exchange,e]
  by_cases f : z=b
  · subst z; simp [swap,SlideCore.exchange,e,cell_ne hb ha e]
  simp [swap,SlideCore.exchange,e,f,cell_ne hz ha e,cell_ne hz hb f]


theorem one_slide {s u : SlideCore.Cell} (hx : Filled n x) (atS : cell x.2=s)
    (hu : SlideCore.inside n u) (adj : SlideCore.dist s u=1) :
    ∃ y, RealEdge n x y ∧ cell y.2=u ∧ (∀ i,
      SlideCore.exchange s u (cell (y.1 i))=cell (x.1 i)) ∧
      SlideCore.exchange s u (cell y.2)=cell x.2 := by
  have hs : x.2=pos s := by rw [←atS,pos_cell hx.1.blank]
  have near : Adj x.2 (pos u) := by
    rw [hs]
    unfold SlideCore.dist at adj
    simp only [Adj,pos]
    omega
  have su : s≠u := by
    intro e
    subst u
    simp [SlideCore.dist] at adj
  have ux : pos u≠x.2 := by
    intro eq
    rw [←eq,cell_pos] at atS
    exact su atS.symm
  refine ⟨(scatter x.1 x.2 (pos u),pos u),
    ⟨hx.1,pos_ok hu,near,rfl,hx.2 _ (pos_ok hu) ux⟩,cell_pos u,?_,?_⟩
  · intro i
    have diff : cell (x.1 i)≠s :=
      fun e => hx.1.apart i (cell_inj (hx.1.labeled i) hx.1.blank (e.trans atS.symm))
    by_cases moved : x.1 i=pos u
    · simp [scatter,moved,atS,SlideCore.exchange,cell_pos]
    have frozen : cell (x.1 i)≠u :=
      fun e => moved (cell_inj (hx.1.labeled i) (pos_ok hu) (e.trans (cell_pos u).symm))
    simp [scatter,moved,SlideCore.exchange,frozen,diff]
  · simp [SlideCore.exchange,cell_pos,atS,Ne.symm su]

theorem simulate_run {A B : SlideCore.Board} {s t : SlideCore.Cell}
    (path : SlideCore.Run n A B s t k) (hx : Filled n x) (atS : cell x.2=s) :
    ∃ y, Arrive n x y ∧ cell y.2=t ∧ (∀ i, B (cell (y.1 i))=A (cell (x.1 i))) ∧
      B (cell y.2)=A (cell x.2) := by
  induction path generalizing x with
  | stop _ => exact ⟨x,arrive_refl hx,atS,fun _ => rfl,rfl⟩
  | @step A B s u t _ _ hu adj _ ih =>
    obtain ⟨w,e,toU,mark,blank⟩ := one_slide hx atS hu adj
    obtain ⟨y,route,last,tiles,z⟩ := ih (advance hx e) toU
    have one : Arrive n x w := ⟨advance hx e,1,.snoc .root e⟩
    refine ⟨y,one.join route,last,?_,?_⟩
    · intro i
      rw [tiles,SlideCore.swap,mark]
    · rw [z,SlideCore.swap,blank]

theorem physical_pair {t : SlideCore.Cell}
    (hx : Filled n x) (ha : InBoard n a) (hb : InBoard n b) (hc : InBoard n c) (hd : InBoard n d)
    (path : SlideCore.Run n id
      (SlideCore.swap (cell c) (cell d) (SlideCore.swap (cell a) (cell b) id))
      (cell x.2) t k) :
    Arrive n x (image (fun z => swap c d (swap a b z)) x) := by
  obtain ⟨y,walk,_,number,blank⟩ := simulate_run path hx rfl
  have identify (u v : Pos) (hu : InBoard n u) (hv : InBoard n v)
      (e : SlideCore.exchange (cell a) (cell b)
        (SlideCore.exchange (cell c) (cell d) (cell v))=cell u) :
      v=swap c d (swap a b u) := by
    apply cell_inj hv (swap_valid hc hd (swap_valid ha hb hu))
    rw [cell_swap hc hd (swap_valid ha hb hu),cell_swap ha hb hu,←e,
        SlideCore.exchange_twice,SlideCore.exchange_twice]
  have eq : y=image (fun z => swap c d (swap a b z)) x := by
    apply Prod.ext
    · funext i
      exact identify _ _ (hx.1.labeled i) (walk.1.1.labeled i) (number i)
    · exact identify _ _ hx.1.blank walk.1.1.blank blank
  exact eq ▸ walk

theorem pair_moves (hn : 5≤n) (hx : Filled n x)
    (ha : InBoard n a) (hb : InBoard n b) (hc : InBoard n c) (hd : InBoard n d)
    (sa : x.2≠a) (sb : x.2≠b) (sc : x.2≠c) (sd : x.2≠d) (ab : a≠b) (cd : c≠d) :
    Arrive n x (image (fun z => swap c d (swap a b z)) x) := by
  have bounds : SlideCore.fits n (0,0) n n := by simp [SlideCore.fits,hn]
  have s := hx.1.blank
  exact physical_pair hx ha hb hc hd (SlideCore.local_transport.2 id bounds
    (cell_ok s) (cell_ok ha) (cell_ok hb) (cell_ok hc) (cell_ok hd)
    (cell_ne s ha sa) (cell_ne s hb sb) (cell_ne s hc sc) (cell_ne s hd sd)
    (cell_ne ha hb ab) (cell_ne hc hd cd))

#print axioms simulate_run
#print axioms pair_moves
end OptimalSearch.Sliding.Hard
