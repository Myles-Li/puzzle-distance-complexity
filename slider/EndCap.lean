-- SPDX-License-Identifier: MIT
import BoardWalk

/-!
封闭端头 U 只经邻块 N 进出。当 N 恰付六步时，N 的三枚非门牌始终留在区内。
空格每次进 U 都临时把一枚 U 牌寄存到 N 的唯一空位，离开时只能推回此牌。
两次有净作用的内部闭环各至少花六步。下文直接从整条任意走法导出。
-/
namespace TileCharge

theorem Mark.uniques (m : Mark) : Unique m.support ∧ Unique m.labels := by
  have ab : m.a ≠ m.b := by
    intro eq
    have h := m.rank_values.1
    rw [eq, m.rank_values.2.1] at h
    contradiction
  have ad : m.a ≠ m.d := by
    intro eq
    have h := m.rank_values.1
    rw [eq, m.rank_values.2.2.1] at h
    contradiction
  have bd : m.b ≠ m.d := by
    intro eq
    have h := m.rank_values.2.1
    rw [eq, m.rank_values.2.2.1] at h
    contradiction
  obtain ⟨ga,gb,gd⟩ := m.gate_ne
  simp [Mark.support,Mark.labels,Unique,ab,ad,bd,ga,gb,gd]

theorem Mark.support_labels {m : Mark} {i : Cell} (h : i ∈ m.support) : i ∈ m.labels := by
  change i ∈ m.support ++ [m.g]
  exact (append_mem _ _ _).mpr (.inl h)

theorem Mark.destination {m : Mark} {c : Arr} (cyc : m.cycled c)
    {i : Cell} (h : i ∈ m.support) : c i ∈ m.labels := by
  simp [Mark.support] at h
  rcases h with rfl | rfl | rfl <;> simp [Mark.labels, cyc.1,cyc.2.1,cyc.2.2.1]

theorem Mark.destination_changed {m : Mark} {c : Arr} (cyc : m.cycled c)
    {i : Cell} (h : i ∈ m.support) : c i ≠ i := by
  simp [Mark.support] at h
  obtain ⟨ab, bd, da, _⟩ := cyc
  obtain ⟨ra,rb,rd,_⟩ := m.rank_values
  rcases h with rfl | rfl | rfl <;> intro equal
  · rw [ab] at equal
    rw [equal, ra] at rb
    contradiction
  · rw [bd] at equal
    rw [equal, rb] at rd
    contradiction
  · rw [da] at equal
    rw [equal, rd] at ra
    contradiction

theorem Unique.image {s : List Cell} {a : Arr} (h : Unique s) (inj : Inj a) :
    Unique (s.map a) := by
  induction s with
  | nil => trivial
  | cons i s ih =>
    refine ⟨?_,ih h.2⟩
    intro bad
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp bad
    exact h.1 (inj _ _ eq ▸ hj)

-- 四格中已有三枚自己的牌，其余的牌至多一个。
theorem Mark.one_guest (m : Mark) {a : Arr} (inj : Inj a)
    (stay : ∀ i, i ∈ m.support → a i ∈ m.labels)
    {x y : Cell} (hx : x ∉ m.support) (hy : y ∉ m.support)
    (ix : a x ∈ m.labels) (iy : a y ∈ m.labels) : x = y := by
  by_cases eq : x = y
  · exact eq
  have u : Unique (x :: y :: m.support) := ⟨by simp [eq,hx],hy,m.uniques.1⟩
  have count := subset_length _ m.labels (u.image inj) (by
    intro j hj
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hj
    subst j
    rcases List.mem_cons.mp hi with e | tail
    · exact e.symm ▸ ix
    rcases List.mem_cons.mp tail with e | inside
    · exact e.symm ▸ iy
    exact stay i inside)
  simp [Mark.support,Mark.labels] at count

theorem FirstIn.mem {s : List Cell} {g : Cell} {ys : List Cell}
    (h : FirstIn s g ys) : g ∈ ys := by
  induction ys with
  | nil => contradiction
  | cons x ys ih =>
    rw [FirstIn] at h
    split at h
    · exact List.mem_cons.mpr (.inl h.symm)
    exact List.mem_cons.mpr (.inr (ih h))

structure Keep (m : Mark) (a c : Arr) (xs : List Cell) : Prop where
  inside : ∀ i, i ∈ m.support → a i ∈ m.labels
  straight : ∀ i, i ∈ m.support → moves i xs ≤ MD (a i) (c i)

theorem Run.keep_six {β : Cell} {c : Arr} {xs : List Cell} (h : Run β id xs c)
    (m : Mark) (out : β ∉ m.labels) (cyc : m.cycled c) (low : bill m.labels xs ≤ 6) :
    Keep m id c xs := by
  obtain ⟨na,nb,nd,ng⟩ := m.outside out
  have first := h.gate_first m out cyc low
  have touched := h.touched m.g ng (fun _ _ he => he) first.mem
  have gate := h.fixed m.g ng cyc.2.2.2.symm touched
  have aa := h.cost m.a na
  have bb := h.cost m.b nb
  have dd := h.cost m.d nd
  have sum := (m.need_four cyc).1
  simp only [Mark.labels,bill] at low
  simp only [Mark.support,need] at sum
  refine ⟨fun _ hi => Mark.support_labels hi,?_⟩
  intro i hi
  simp [Mark.support] at hi
  rcases hi with rfl | rfl | rfl <;> omega

theorem Keep.next {m : Mark} {β t : Cell} {a c : Arr} {xs : List Cell}
    (k : Keep m a c (t :: xs)) (out : β ∉ m.labels) (cyc : m.cycled c)
    (e : Adj (a β) (a t)) (tail : Run β (slide β t a) xs c) :
    Keep m (slide β t a) c xs := by
  have step : ∀ i, i ∈ m.support → slide β t a i ∈ m.labels ∧
      moves i xs ≤ MD (slide β t a i) (c i) := by
    intro i hi
    have ni : i ≠ β := fun e => out (e ▸ Mark.support_labels hi)
    obtain ⟨inside,opt⟩ := m.opt_step ni e tail ((m.cover _).mpr (k.inside _ hi))
      ((m.cover _).mpr (Mark.destination cyc hi)) (k.straight _ hi)
    exact ⟨(m.cover _).mp inside,opt⟩
  exact ⟨fun i h => (step i h).1, fun i h => (step i h).2⟩


variable {β t j : Cell} {a c : Arr} {xs : List Cell} {u n : Mark}

theorem slide_twice (nt : t ≠ β) (a : Arr) : slide β t (slide β t a) = a := by
  funext i
  by_cases b : i = β
  · subst i
    simp [slide,nt]
  by_cases m : i = t
  · subst i
    simp [slide,nt]
  simp [slide,b,m]

-- 空格闭路少于四步，可能的两步只能原路往返。
theorem Run.short_closed (h : Run β a xs c) (inj : Inj a) (loop : c β = a β)
    (short : xs.length < 4) : c = a := by
  cases h with
  | nil => rfl
  | @cons a c t xs nt e tail =>
    cases tail with
    | nil =>
      have : a t = a β := by simpa [slide] using loop
      exact False.elim (nt (inj _ _ this))
    | @cons _ _ j ys nj ej rest =>
      cases rest with
      | nil =>
        have eq : slide β t a j = slide β t a t := by
          simpa [slide,nt,nj] using loop
        have jt := slide_inj inj nt _ _ eq
        subst j
        exact slide_twice nt a
      | @cons _ _ k zs _ ek last =>
        cases last with
        | cons => simp at short; omega
        | nil =>
          have cl : slide β j (slide β t a) k = a β := by simpa [slide] using loop
          rw [cl] at ek
          rw [show slide β t a β = a t by simp [slide]] at ej
          rw [show slide β j (slide β t a) β = slide β t a j by simp [slide]] at ek
          unfold Adj at e ej ek
          omega

theorem visit_head (β : Cell) (a : Arr) (xs : List Cell) : a β ∈ visits β a xs := by
  cases xs <;> simp [visits]

-- 通道只约束相邻格。两个块内都允许任意实际走法。
structure Channel (u n : Mark) : Prop where
  apart : ∀ x, x ∈ u.labels → x ∉ n.labels
  unique : ∀ w, w ∈ n.labels → ∀ p q, p ∈ u.labels → q ∈ u.labels →
    Adj w p → Adj w q → p = q
  changed : ∀ w, w ∈ n.labels → ∀ p, p ∈ u.labels → Adj w p → p ∈ u.support

-- 本次走法没有经过 U 旁边的外格。
def Sealed (u n : Mark) (β : Cell) (a : Arr) (xs : List Cell) :=
  ∀ x, x ∈ visits β a xs → ∀ y, y ∈ u.labels → Adj x y → x ∈ u.labels ∨ x ∈ n.labels

theorem Sealed.next (lock : Sealed u n β a (t :: xs)) : Sealed u n β (slide β t a) xs :=
  fun x hx y hy e => lock x (by rw [visits]; exact List.mem_cons.mpr (.inr hx)) y hy e

def Packed (u : Mark) (a : Arr) := ∀ i, a i ∈ u.labels ↔ i ∈ u.labels

def Opened (u : Mark) (β t : Cell) (a : Arr) :=
  ∀ i, a i ∈ u.labels ↔ i = β ∨ (i ∈ u.labels ∧ i ≠ t)

theorem Packed.enter (pack : Packed u a) (out : β ∉ u.labels) (it : t ∈ u.labels) :
    Opened u β t (slide β t a) := by
  intro i
  have ne : t ≠ β := fun e => out (e ▸ it)
  by_cases b : i = β
  · subst i
    simp [slide,(pack t).mpr it]
  by_cases m : i = t
  · subst i
    simp [slide,ne,pack β,out]
  simp [slide,b,m,pack i]

theorem Opened.stay (op : Opened u β t a) (inside : a j ∈ u.labels) :
    Opened u β t (slide β j a) := by
  intro i
  have hole := (op β).mpr (.inl rfl)
  by_cases b : i = β
  · subst i
    simp [slide,inside]
  by_cases m : i = j
  · subst i
    rw [← op]
    simp [slide,b,hole,inside]
  simp [slide,b,m,op i]

theorem Opened.close (op : Opened u β t a) (out : β ∉ u.labels) (it : t ∈ u.labels) :
    Packed u (slide β t a) := by
  intro i
  have ne : t ≠ β := fun e => out (e ▸ it)
  have hole := (op β).mpr (.inl rfl)
  by_cases b : i = β
  · subst i
    simp [slide,out,op t,ne]
  by_cases m : i = t
  · subst i
    simp [slide,ne,hole,it]
  simp [slide,b,m,op i]


structure Resume (u n : Mark) (β : Cell) (a c : Arr) (xs : List Cell) : Prop where
  run : Run β a xs c
  inj : Inj a
  keep : Keep n a c xs
  pack : Packed u a
  lock : Sealed u n β a xs

-- 已进入 U，分离出到首次退出为止的走法。寄存在 N 的牌 t 一直不动，退出时只能推回 t。
theorem Run.until_close (h : Run β a xs c) (ch : Channel u n)
    (ou : β ∉ u.labels) (onb : β ∉ n.labels) (finish : c β ∉ u.labels)
    (cyc : n.cycled c) (inj : Inj a) (keep : Keep n a c xs)
    (it : t ∈ u.labels) (nt : a t ∈ n.labels) (op : Opened u β t a)
    (lock : Sealed u n β a xs) :
    ∃ pre b ys, xs = pre ++ t :: ys ∧ Run β a pre b ∧
      b β ∈ u.labels ∧ b t = a t ∧ Adj (b β) (a t) ∧
      bill u.labels xs = pre.length + 1 + bill u.labels ys ∧
      Resume u n β (slide β t b) c ys := by
  induction h with
  | nil =>
    exact False.elim (finish ((op β).mpr (.inl rfl)))
  | @cons a c j xs nj e tail ih =>
    have hole := (op β).mpr (.inl rfl)
    have keep' := keep.next onb cyc e tail
    have inj' := slide_inj inj nj
    have lock' := lock.next
    by_cases jIn : a j ∈ u.labels
    · obtain ⟨jun,jt⟩ := ((op j).mp jIn).resolve_left nj
      have tb : t ≠ β := fun eq => ou (eq ▸ it)
      have fixed : slide β j a t = a t := by simp [slide,tb,Ne.symm jt]
      obtain ⟨pre,b,ys,eq,path,ib,bt,adj,total,done⟩ :=
        ih finish cyc inj' keep' (by rw [fixed]; exact nt) (op.stay jIn) lock'
      rw [fixed] at bt adj
      refine ⟨j :: pre,b,ys,by rw [eq]; rfl,.cons nj e path,ib,bt,adj,?_,done⟩
      rw [bill_step _ _ _ u.uniques.2,if_pos jun,total,List.length_cons]
      omega
    have next : a j ∈ visits β (slide β j a) xs := by
      have head := visit_head β (slide β j a) xs
      rwa [show slide β j a β = a j by simp [slide]] at head
    have rev : Adj (a j) (a β) := by unfold Adj at *; omega
    have near := (lock' _ next _ hole rev).resolve_left jIn
    have no : j ∉ n.support := by
      intro bad
      have hit := keep'.inside j bad
      rw [show slide β j a j = a β by simp [slide,nj]] at hit
      exact ch.apart _ hole hit
    have nott : t ∉ n.support := fun ht => ch.apart _ it (Mark.support_labels ht)
    have same := n.one_guest inj keep.inside no nott near nt
    subst j
    refine ⟨[],a,xs,rfl,.nil a,hole,rfl,e,?_,tail,inj',keep',op.close ou it,lock'⟩
    rw [bill_step _ _ _ u.uniques.2, if_pos it]
    rfl

#print axioms Run.until_close


-- 结算一次或多次访问。若只发生一次非平凡闭环，就有一枚原来在进出口上的牌不变。
def Effect (u : Mark) (a c : Arr) (cost : Nat) :=
  (∀ i, i ∈ u.labels → c i = a i) ∨
    (6 ≤ cost ∧ (12 ≤ cost ∨ ∃ i, i ∈ u.labels ∧ a i ∈ u.support ∧ c i = a i))

theorem Effect.enlarge {a' : Arr} {v w : Nat} (h : Effect u a' c v)
    (same : ∀ i, i ∈ u.labels → a' i = a i) (le : v ≤ w) : Effect u a c w := by
  rcases h with still | ⟨cost,more | ⟨i,hi,supp,fixed⟩⟩
  · exact Or.inl (fun i hi => (still i hi).trans (same i hi))
  · exact Or.inr ⟨by omega,Or.inl (by omega)⟩
  exact Or.inr ⟨by omega,Or.inr ⟨i,hi,by rwa [← same i hi],fixed.trans (same i hi)⟩⟩

theorem Resume.effect (start : Resume u n β a c xs) (ch : Channel u n)
    (ou : β ∉ u.labels) (onb : β ∉ n.labels) (finish : c β ∉ u.labels)
    (cyc : n.cycled c) (fuel : Nat) (len : xs.length ≤ fuel) :
    Effect u a c (bill u.labels xs) := by
  induction fuel generalizing a xs with
  | zero =>
    cases start.run with
    | nil => exact Or.inl (fun _ _ => rfl)
    | cons => simp at len
  | succ k ih =>
    obtain ⟨run,inj,keep,pack,lock⟩ := start
    cases run with
    | nil => exact Or.inl (fun _ _ => rfl)
    | @cons a _ t xs nt e tail =>
      have keep' := keep.next onb cyc e tail
      have inj' := slide_inj inj nt
      have lock' := lock.next
      have no : a β ∉ u.labels := fun mem => ou ((pack β).mp mem)
      rw [bill_step _ _ _ u.uniques.2]
      by_cases it : t ∈ u.labels
      · rw [if_pos it]
        have at' := (pack t).mpr it
        have near := (lock _ (visit_head _ _ _) _ at' e).resolve_left no
        have stored : slide β t a t = a β := by simp [slide,nt]
        obtain ⟨pre,b,ys,split,path,ib,_,adj,total,done⟩ :=
          tail.until_close ch ou onb finish cyc inj' keep' it (by rw [stored]; exact near)
            (pack.enter ou it) lock'
        rw [stored] at adj
        have back : Adj (a β) (b β) := by unfold Adj at *; omega
        have same := ch.unique _ near _ _ ib at' back e
        have smaller : ys.length ≤ k := by
          rw [split] at len
          simp only [List.length_cons,List.length_append] at len
          omega
        have later := ih done smaller
        by_cases short : pre.length < 4
        · have loop : b β = slide β t a β := by simpa [slide] using same
          have closed := path.short_closed inj' loop short
          rw [closed,slide_twice nt] at later
          exact later.enlarge (fun _ _ => rfl) (by omega)
        have six : 6 ≤ 1 + bill u.labels xs := by omega
        rcases later with still | ⟨cost,_⟩
        · have anchor : c t = a t := by
            rw [still t it]
            simp [slide,nt,same]
          exact Or.inr ⟨six,Or.inr ⟨t,it,ch.changed _ near _ at' e,anchor⟩⟩
        exact Or.inr ⟨six,Or.inl (by omega)⟩
      rw [if_neg it]
      have fix : ∀ i, i ∈ u.labels → slide β t a i = a i := by
        intro i hi
        have ib : i ≠ β := fun e => ou (e ▸ hi)
        have iv : i ≠ t := fun e => it (e ▸ hi)
        simp [slide,ib,iv]
      have full : Packed u (slide β t a) := by
        intro i
        by_cases b : i = β
        · subst i
          simp [slide,pack t,it,ou]
        by_cases m : i = t
        · subst i
          simp [slide,nt,no,it]
        simp [slide,b,m,pack i]
      have small : xs.length ≤ k := by simp at len; exact len
      have later := ih (show Resume u n β (slide β t a) c xs from
        ⟨tail,inj',keep',full,lock'⟩) small
      exact later.enlarge fix (by omega)

#print axioms Resume.effect


theorem Run.cap_twelve (h : Run β id xs c) (ch : Channel u n)
    (ou : β ∉ u.labels) (onb : β ∉ n.labels) (finish : c β ∉ u.labels)
    (cu : u.cycled c) (cn : n.cycled c) (cheap : bill n.labels xs ≤ 6)
    (lock : Sealed u n β id xs) : 12 ≤ bill u.labels xs := by
  have start : Resume u n β id c xs :=
    ⟨h,fun _ _ e => e,h.keep_six n onb cn cheap,fun _ => Iff.rfl,lock⟩
  have effect := start.effect ch ou onb finish cn xs.length (Nat.le_refl _)
  rcases effect with fixed | ⟨_,cost | ⟨i,_,hi,still⟩⟩
  · have ma : u.a ∈ u.support := by simp [Mark.support]
    exact False.elim (Mark.destination_changed cu ma (fixed _ (Mark.support_labels ma)))
  · exact cost
  exact False.elim (Mark.destination_changed cu hi still)

-- 顶边 U，右侧紧邻 N。允许 U、N 两种环向。
structure TopCap (u n : Mark) : Prop where
  top : u.lo.2 = 0
  gate : u.g = u.lo
  next : n.lo = (u.lo.1+2,0)

def leftStar (u : Mark) : Cell := (u.lo.1-1,0)

theorem TopCap.channel (cap : TopCap u n) : Channel u n := by
  obtain ⟨top,gate,offset⟩ := cap
  constructor
  · intro x ux nx
    rw [← u.cover] at ux
    rw [← n.cover] at nx
    simp only [Inside,Mark.rect,top,offset] at ux nx
    omega
  · intro w nw p q up uq aw bw
    rw [← n.cover] at nw
    rw [← u.cover] at up uq
    simp only [Inside,Mark.rect,top,offset,Adj] at nw up uq aw bw
    apply Prod.ext <;> omega
  · intro w nw p up aw
    have np : p ≠ u.g := by
      rw [← n.cover] at nw
      intro eq
      rw [eq,gate] at aw
      simp only [Inside,Mark.rect,top,offset,Adj] at nw aw
      omega
    simpa [Mark.support] using u.support_inside ((u.cover p).mpr up) np

theorem TopCap.approach (cap : TopCap u n) {x : Cell} (top : 0 ≤ x.2)
    (out : x ∉ u.labels) (e : Adj x u.g) : x = leftStar u := by
  rw [← u.cover] at out
  rw [cap.gate] at e
  simp only [Inside,Mark.rect,Adj,cap.top] at out e
  unfold leftStar
  apply Prod.ext <;> simp only <;> omega

theorem FirstIn.head {s : List Cell} {g : Cell} (h : FirstIn s g (visits β a xs))
    (inside : a β ∈ s) : a β = g := by
  cases xs <;> simpa [visits,FirstIn,inside] using h

def TopRow (β : Cell) (a : Arr) (xs : List Cell) :=
  ∀ x, x ∈ visits β a xs → 0 ≤ x.2

-- 若首次到达 U 的门，只可能经过左星格及它的前驱。前驱尚在 U 外。
theorem Run.before_door (h : Run β a xs c) (cap : TopCap u n)
    (out : a β ∉ u.labels) (top : TopRow β a xs)
    (first : FirstIn u.labels u.g (visits β a xs)) :
    a β = leftStar u ∨ ∃ x, x ∈ visits β a xs ∧ leftStar u ∈ visits β a xs ∧
      x ∉ u.labels ∧ Adj x (leftStar u) := by
  induction h with
  | nil => simp [visits,FirstIn,out] at first
  | @cons a c t xs _ e tail ih =>
    have step : slide β t a β = a t := by simp [slide]
    have next : TopRow β (slide β t a) xs :=
      fun x hx => top x (by rw [visits]; exact List.mem_cons.mpr (.inr hx))
    rw [visits, FirstIn, if_neg out] at first
    by_cases entered : slide β t a β ∈ u.labels
    · have here := first.head entered
      rw [step] at here
      rw [here] at e
      exact Or.inl (cap.approach (top _ (visit_head _ _ _)) out e)
    rcases ih entered next first with near | ⟨x,hx,hs,ux,adj⟩
    · have star := visit_head β (slide β t a) xs
      rw [near] at star
      rw [step] at near
      rw [near] at e
      exact Or.inr ⟨a β,visit_head _ _ _,by rw [visits]; exact List.mem_cons.mpr (.inr star),out,e⟩
    rw [visits]
    exact Or.inr ⟨x,List.mem_cons.mpr (.inr hx),List.mem_cons.mpr (.inr hs),ux,adj⟩

#print axioms Run.cap_twelve
#print axioms TopCap.channel
#print axioms Run.before_door


-- f 可取所有尚未用于角落根分量和交口收费的受访外格。
-- 只需核查两个局部封闭条件，允许角落分量贴到更远处。
structure FreeRim (u n : Mark) (vis f : List Cell) : Prop where
  rim : ∀ x, x ∈ vis → x ∉ u.labels → x ∉ n.labels →
    ∀ y, y ∈ u.labels → Adj x y → x ∈ f
  around : leftStar u ∈ vis → ∀ x, x ∈ vis → x ∉ u.labels → Adj x (leftStar u) → x ∈ f

theorem FreeRim.star {vis f : List Cell} (fr : FreeRim u n vis f)
    (cap : TopCap u n) (seen : leftStar u ∈ vis) : leftStar u ∈ f := by
  have noU : leftStar u ∉ u.labels := by
    rw [← u.cover]
    simp only [Inside,Mark.rect,leftStar]
    omega
  have noN : leftStar u ∉ n.labels := by
    rw [← n.cover]
    simp only [Inside,Mark.rect,leftStar,cap.next]
    omega
  exact fr.rim _ seen noU noN u.g (by simp [Mark.labels]) (by
    rw [cap.gate]
    exact Or.inr ⟨cap.top.symm,Or.inl (by simp only [leftStar]; omega)⟩)

theorem FreeRim.empty {f : List Cell} (fr : FreeRim u n (visits β a xs) f)
    (zero : f.length = 0) : Sealed u n β a xs := by
  intro x hx y hy e
  by_cases xu : x ∈ u.labels
  · exact Or.inl xu
  by_cases xn : x ∈ n.labels
  · exact Or.inr xn
  have mem := fr.rim x hx xu xn y hy e
  cases f <;> simp_all

theorem Run.two_free {f : List Cell} (h : Run β id xs c) (cap : TopCap u n)
    (out : β ∉ u.labels) (start : β ≠ leftStar u) (top : TopRow β id xs)
    (fr : FreeRim u n (visits β id xs) f) (first : FirstIn u.labels u.g (visits β id xs)) :
    2 ≤ f.length := by
  obtain ⟨x,hx,star,outside,e⟩ := (h.before_door cap out top first).resolve_left start
  have xs' := fr.around star _ hx outside e
  have ms := fr.star cap star
  have ne : x ≠ leftStar u := by intro eq; subst x; unfold Adj at e; omega
  have len := subset_length [x,leftStar u] f (by simp [Unique,ne]) (by
    intro y hy
    simp at hy
    rcases hy with rfl | rfl <;> assumption)
  exact len

-- 单位仍按一步滑动计数。两块的基费十二，加上至少四步。
theorem Run.cap_units {f : List Cell} (h : Run β id xs c) (cap : TopCap u n)
    (ou : β ∉ u.labels) (onb : β ∉ n.labels) (finish : c β ∉ u.labels)
    (cu : u.cycled c) (cn : n.cycled c) (start : β ≠ leftStar u)
    (top : TopRow β id xs) (fr : FreeRim u n (visits β id xs) f) :
    16 ≤ bill u.labels xs + bill n.labels xs + 2 * f.length := by
  have sixU := h.six u ou cu
  have sixN := h.six n onb cn
  by_cases cheap : bill u.labels xs ≤ 6
  · have two := h.two_free cap ou start top fr (h.gate_first u ou cu cheap)
    omega
  have evenU := h.even_four u ou cu
  by_cases fee : 0 < f.length
  · omega
  by_cases low : bill n.labels xs ≤ 6
  · have hi := h.cap_twelve cap.channel ou onb finish cu cn low (fr.empty (by omega))
    omega
  have evenN := h.even_four n onb cn
  omega

#print axioms Run.two_free
#print axioms Run.cap_units


theorem FreeRim.rev {vis f : List Cell} (fr : FreeRim u n vis f) :
    FreeRim u n vis.reverse f := by
  constructor
  · intro x hx
    exact fr.rim x ((Physical.mem_rev _ _).mp hx)
  intro star x hx
  exact fr.around ((Physical.mem_rev _ _).mp star) x ((Physical.mem_rev _ _).mp hx)

end TileCharge
