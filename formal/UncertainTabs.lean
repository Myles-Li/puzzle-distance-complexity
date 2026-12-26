-- SPDX-License-Identifier: MIT
-- 一个选择点的两种出边占相邻列。未用的那一列只记备选端点一个点。
import Uncertain
namespace LoopLock.Family.Net
set_option maxHeartbeats 900000
variable {I : Type} {G : Net I} {x y : I → Bool}

def twin (G : Net I) (x : I → Bool) (i : I) : List Slot :=
  let l := G.dest i false
  let r := G.dest i true
  if x i then [(l,l),(G.pin i,r)] else [(G.pin i,l),(r,r)]

def addons (G : Net I) (x : I → Bool) : List I → List Slot
  | [] => []
  | i::l => G.twin x i ++ G.addons x l

def tabs (G : Net I) (x : I → Bool) := G.core ++ G.addons x G.ids
def size (G : Net I) := G.core.length+2*G.ids.length

theorem addons_size (G : Net I) (x : I → Bool) (l : List I) :
    (G.addons x l).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [addons,List.length_append,ih,twin]
    simp only [List.length_cons]
    split <;> simp <;> omega

theorem tab_len (G : Net I) (x : I → Bool) : (G.tabs x).length=G.size := by
  rw [tabs,List.length_append,addons_size,size]

theorem Sound.diff (h : G.Sound) : distinct G.vs := (h.graphs (fun _ => false)).points

theorem Sound.chosen (h : G.Sound) (i : I) : G.pin i∈G.pins :=
  List.mem_map.mpr ⟨i,h.all i,rfl⟩

theorem Sound.apart (h : G.Sound) {v : Int} (m : v∈G.base) (i : I) : v≠G.pin i :=
  fun e => (distinct_cat.mp h.diff).2.2 v m (e.symm ▸ h.chosen i)

theorem Sound.notPin (h : G.Sound) (i j : I) (b) : G.pin i≠G.dest j b :=
  Ne.symm (h.apart (h.target j b) i)

theorem pin_count (h : G.Sound) (x : I → Bool) (i : I) (l : List I) :
    degree (G.addons x l) (G.pin i)=
    isum (fun v => if v=G.pin i then 1 else 0) (l.map G.pin) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    unfold degree at *
    rw [addons,isum_cat,ih,List.map_cons,isum]
    have f := h.notPin i j false
    have t := h.notPin i j true
    by_cases c : G.pin j=G.pin i
    · cases jx : x j <;> simp [twin,jx,isum,bit,c,f,t]
    have d := Ne.symm c
    simp only [twin]
    split <;> simp [isum,bit,c,d,f,t]

theorem pin_degree (h : G.Sound) (x : I → Bool) (i : I) :
    degree (G.tabs x) (G.pin i)=2 := by
  have e := pin_count h x i G.ids
  rw [←pins,isum_indicator (distinct_cat.mp h.diff).2.1 _,if_pos (h.chosen i)] at e
  have z := h.core_pin i
  unfold degree at *
  rw [tabs,isum_cat,e,z]; rfl

def no (I : Type) (_ : I) := false
def yes (I : Type) (_ : I) := true

theorem base_columns (h : G.Sound) {v : Int} (m : v∈G.base) (x : I → Bool) (l : List I) :
    degree (G.addons x l) v = degree (l.map (G.link (no I))) v+
                             degree (l.map (G.link (yes I))) v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have c := h.apart m i
    unfold degree at *
    rw [addons,isum_cat,ih,List.map_cons,List.map_cons,isum,isum]
    simp only [twin]
    split <;> simp [link,no,yes,isum,bit,c] <;> omega

theorem base_degree (h : G.Sound) {v : Int} (m : v∈G.base) (x : I → Bool) :
    degree (G.tabs x) v+degree G.core v=
      degree (G.edges (no I)) v+degree (G.edges (yes I)) v := by
  have c := base_columns h m x G.ids
  unfold degree at *
  rw [tabs,edges,edges,isum_cat,isum_cat,isum_cat,c]; omega

theorem pos_degree (es : List Slot) (v : Int) : 0≤degree es v := by
  induction es with
  | nil => exact Int.le_refl _
  | cons s es ih =>
    have b := binary_bit v s
    change 0≤bit v s+degree es v
    omega

theorem bound (h : G.Sound) {v : Int} (m : v∈G.base) (x : I → Bool) :
    degree (G.tabs x) v≤8 := by
  have w : v∈G.vs := mem_cat.mpr (Or.inl m)
  have b := (h.graphs (no I)).degree_bound _ w
  have c := (h.graphs (yes I)).degree_bound _ w
  have e := base_degree h m x
  have f := pos_degree G.core v
  omega

theorem digit (h : G.Sound) (x : I → Bool) {v : Int} (m : v∈G.vs) :
    degree (G.tabs x) v=degree (G.tabs (no I)) v := by
  rcases mem_cat.mp m with m|m
  · have a := base_degree h m x
    have b := base_degree h m (no I)
    omega
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  rw [pin_degree h,pin_degree h]

theorem two_cols {u v : Int} (ne : u≠v) (w : Int) : shared u v (w,w)=0 := by
  have a : ¬ (bit u (w,w)=1 ∧ bit v (w,w)=1) := by
    simp only [bit_one,or_self]; exact fun s => ne (s.1.trans s.2.symm)
  exact if_neg a

theorem shared_parts (G : Net I) (x : I → Bool) {u v : Int} (ne : u≠v) (l : List I) :
    isum (shared u v) (G.addons x l)=isum (shared u v) (l.map (G.link x)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [addons,isum_cat,ih,List.map_cons,isum]
    cases e : x i <;> simp [twin,link,e,isum,two_cols ne]

theorem shared_total (h : G.Sound) (x : I → Bool) {u v : Int} (ne : u≠v) :
    isum (shared u v) (G.tabs x)=edgeWeight (G.edges x) u v := by
  rw [←edge_shared (h.graphs x).simple ne,tabs,edges,isum_cat,isum_cat,shared_parts _ _ ne]

#print axioms shared_total
#print axioms digit
end LoopLock.Family.Net

