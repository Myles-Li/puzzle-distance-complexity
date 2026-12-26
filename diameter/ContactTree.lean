-- SPDX-License-Identifier: MIT
-- 把四向交口接入序列与管上的割联系起来。只引用下游的实际定义。
import Contact

namespace CutTree
open Junction

def Flat {T : Type} (f : T → Prop) (l : List T) : Prop :=
  ∀ x, x ∈ l → ∀ y, y ∈ l → (f x ↔ f y)

def Covered (g : Net) (u vs : Tubes) : Prop :=
  ∀ f : Nat → Prop, (∀ x, x ∉ u → f x) →
    (∀ v, v ∈ vs → Flat f (g.legs v)) → ∀ x, f x

def Separate (g : Net) (u vs : Tubes) : Prop :=
  ∀ v, v ∈ vs → ∀ i, i ∈ g.legs v → ∃ f : Nat → Prop,
    (∀ x, x ∉ u → ∀ y, y ∉ u → (f x ↔ f y)) ∧
    (∀ w, w ∈ vs → w ≠ v → Flat f (g.legs w)) ∧
    (∀ j, j ∈ g.legs v → (f j ↔ j = i))

variable {g h : Net} {u vs l : Tubes}

-- 两个不同的旧端口至少损失两个新增量。
theorem two_old {x y : Nat} (du : distinct u) (nx : x ∉ u) (ny : y ∉ u)
    (xy : x ≠ y) (xl : x ∈ l) (yl : y ∈ l) :
    u.length + 2 ≤ (unvisited u l).length + l.length := by
  induction l generalizing u with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨dd,mem,len⟩ := drop_spec (x := a) du
    have dx : x ∉ dropId a u := fun z => nx ((mem x).mp z).1
    have dy : y ∉ dropId a u := fun z => ny ((mem y).mp z).1
    have less := (removal (l := t) dd).2.2.2
    simp only [unvisited, List.length_cons]
    rcases List.mem_cons.mp xl with e | ex
    · subst a
      have hl := less ⟨y,(List.mem_cons.mp yl).resolve_left (Ne.symm xy),dy⟩
      rw [if_neg nx] at len
      omega
    rcases List.mem_cons.mp yl with e | ey
    · subst a
      have hl := less ⟨x,ex,dx⟩
      rw [if_neg ny] at len
      omega
    have hi := ih dd dx dy ex ey
    split at len <;> omega

theorem unique_old {x y : Nat} (du : distinct u)
    (four : l.length = 4) (gain : u.length = (unvisited u l).length + 3)
    (xl : x ∈ l) (nx : x ∉ u) (yl : y ∈ l) (ny : y ∉ u) : x = y := by
  apply Classical.byContradiction
  intro ne
  have hl := two_old du nx ny ne xl yl
  omega

theorem covered (tr : Tree g u vs) (du : distinct u) : Covered g u vs := by
  induction tr with
  | done => exact fun _ hf _ x => hf x (by simp)
  | @grow v u vs _ old _ _ ih =>
    obtain ⟨o,ho,no⟩ := old
    obtain ⟨dd,mem,_⟩ := removal (l := g.legs v) du
    intro f hf flat
    apply ih dd f _ (fun w hw => flat w (List.mem_cons_of_mem _ hw))
    intro x nx
    by_cases hx : x ∈ g.legs v
    · exact (flat v (by simp) o ho x hx).mp (hf o no)
    · exact hf x (fun h => nx ((mem x).mpr ⟨h,hx⟩))

-- 给定所有种子管的颜色，树的其余部分可无冲突地染色。
theorem extend (tr : Tree g u vs) (du : distinct u) (p : Nat → Prop) :
    ∃ f : Nat → Prop, (∀ x, x ∉ u → (f x ↔ p x)) ∧
      (∀ w, w ∈ vs → Flat f (g.legs w)) := by
  induction tr generalizing p with
  | done => exact ⟨p, fun _ _ => Iff.rfl, by simp⟩
  | @grow v u vs four old gain _ ih =>
    obtain ⟨o,ho,no⟩ := old
    obtain ⟨dd,mem,_⟩ := removal (l := g.legs v) du
    let q := fun x => if x ∈ g.legs v then p o else p x
    obtain ⟨f,eq,flat⟩ := ih dd q
    have fo : ∀ x, x ∈ g.legs v → (f x ↔ p o) := by
      intro x hx
      exact (eq x (fun h => ((mem x).mp h).2 hx)).trans (by simp [q,hx])
    refine ⟨f,?_,?_⟩
    · intro x nx
      by_cases hx : x ∈ g.legs v
      · rw [unique_old du four gain hx nx ho no]
        exact fo o ho
      · exact (eq x (fun h => nx ((mem x).mp h).1)).trans (by simp [q,hx])
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact fun x hx y hy => (fo x hx).trans (fo y hy).symm
      · exact flat w hw

theorem separate (tr : Tree g u vs) (du : distinct u) : Separate g u vs := by
  induction tr with
  | done => intro v hv; contradiction
  | @grow v u vs four old gain tail ih =>
    obtain ⟨o,ho,no⟩ := old
    obtain ⟨dd,mem,_⟩ := removal (l := g.legs v) du
    intro w hw i hi
    rcases List.mem_cons.mp hw with e | hw
    · subst w
      let p := fun x => if x ∈ g.legs v then x = i else o = i
      obtain ⟨f,eq,flat⟩ := extend tail dd p
      have same : ∀ x, x ∉ u → (f x ↔ o = i) := by
        intro x nx
        apply (eq x (fun h => nx ((mem x).mp h).1)).trans
        by_cases hx : x ∈ g.legs v
        · rw [unique_old du four gain hx nx ho no]
          simp [p]
        · simp [p,hx]
      exact ⟨f,fun x hx y hy => (same x hx).trans (same y hy).symm,
        fun w hm ne => flat w ((List.mem_cons.mp hm).resolve_left ne),
        fun j hj => (eq j (fun h => ((mem j).mp h).2 hj)).trans (by simp [p,hj])⟩
    · obtain ⟨f,base,flat,one⟩ := ih dd w hw i hi
      refine ⟨f,fun x hx y hy => base x (fun h => hx ((mem x).mp h).1)
        y (fun h => hy ((mem y).mp h).1),?_,one⟩
      intro a ha ne
      rcases List.mem_cons.mp ha with rfl | ha
      · exact fun x hx y hy => base x (fun h => ((mem x).mp h).2 hx)
          y (fun h => ((mem y).mp h).2 hy)
      · exact flat a ha ne

theorem avoid (tr : Tree g u vs) (du : distinct u) {v x y : Nat}
    (lx : x ∈ g.legs v) (ly : y ∈ g.legs v) (nx : x ∉ u) (ny : y ∉ u)
    (ne : x ≠ y) : v ∉ vs := by
  intro hv
  obtain ⟨f,base,_,single⟩ := separate tr du v hv x lx
  exact ne (((single y ly).mp ((base x nx y ny).mp ((single x lx).mpr rfl))).symm)

theorem transport (tr : Tree g u vs)
    (same : ∀ v, v ∈ vs → g.legs v = h.legs v) : Tree h u vs := by
  induction tr with
  | done => exact .done
  | @grow v u vs four old gain _ ih =>
    rw [same v (by simp)] at four old gain ih
    exact .grow four old gain (ih (fun w hw => same w (List.mem_cons_of_mem _ hw)))

theorem take_out {a : Nat} (mem : a ∈ vs) :
    ∃ r : Tubes, r.length + 1 = vs.length ∧ (∀ z, z ∈ vs ↔ z = a ∨ z ∈ r) := by
  induction vs with
  | nil => contradiction
  | cons b t ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨t,rfl,fun _ => List.mem_cons⟩
    · obtain ⟨r,hr,hm⟩ := ih h
      refine ⟨b::r,by simp [hr],?_⟩
      intro z
      simp only [List.mem_cons,hm]
      exact or_left_comm

theorem order_aux (n : Nat) (size : vs.length = n) (du : distinct u)
    (four : ∀ v, v ∈ vs → (g.legs v).length = 4) (cv : Covered g u vs)
    (budget : 3 * vs.length ≤ u.length) :
    ∃ ws, Tree g u ws ∧ ws.length = vs.length ∧ (∀ v, v ∈ ws ↔ v ∈ vs) := by
  induction n generalizing u vs with
  | zero =>
    cases vs with
    | cons => contradiction
    | nil =>
      cases u with
      | nil => exact ⟨[],.done,rfl,fun _ => Iff.rfl⟩
      | cons b t =>
        have no := cv (fun i => i ∉ b::t) (fun _ h => h) (by simp) b
        exact False.elim (no (by simp))
  | succ n ih =>
    have old : ∃ v, v ∈ vs ∧ ∃ i, i ∈ g.legs v ∧ i ∉ u := by
      apply Classical.byContradiction
      intro h
      have all : ∀ i, i ∉ u := by
        apply cv (fun i => i ∉ u) (fun _ h => h)
        intro v hv x hx y hy
        exact ⟨fun nx => False.elim (h ⟨v,hv,x,hx,nx⟩),
          fun ny => False.elim (h ⟨v,hv,y,hy,ny⟩)⟩
      cases u with
      | nil => simp at budget; omega
      | cons b t => exact all b (by simp)
    obtain ⟨v,hv,leg⟩ := old
    obtain ⟨r,len,mem⟩ := take_out hv
    obtain ⟨dd,rem,_,strict⟩ := removal (l := g.legs v) du
    have hv4 := four v hv
    have small := strict leg
    have cv' : Covered g (unvisited u (g.legs v)) r := by
      intro f seed flat
      apply cv f (fun x hx => seed x (fun h => hx ((rem x).mp h).1))
      intro w hw
      rcases (mem w).mp hw with e | hr
      · subst w
        have onleg : ∀ i, i ∈ g.legs v → f i :=
          fun i hi => seed i (fun h => ((rem i).mp h).2 hi)
        exact fun x hx y hy => ⟨fun _ => onleg y hy, fun _ => onleg x hx⟩
      · exact flat w hr
    obtain ⟨ws,tr,sw,ms⟩ := ih (vs := r) (by omega) dd
      (fun w h => four w ((mem w).mpr (.inr h))) cv' (by omega)
    have hcount := tr.count
    refine ⟨v :: ws, .grow hv4 leg (by omega) tr, by simp only [List.length_cons]; omega, ?_⟩
    intro w
    rw [List.mem_cons, ms, mem]


theorem four_legs (tr : Tree g u vs) : ∀ v, v ∈ vs → (g.legs v).length = 4 := by
  induction tr with
  | done => simp
  | grow four _ _ _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | h
    · exact four
    · exact ih w h

theorem fresh (tr : Tree g u vs) (du : distinct u) :
    ∀ v, v ∈ vs → ∃ i, i ∈ g.legs v ∧ i ∈ u := by
  induction tr with
  | done => simp
  | @grow v u vs _ _ gain _ ih =>
    intro w hw
    rcases List.mem_cons.mp hw with e | h
    · subst w
      apply Classical.byContradiction
      intro ne
      have same (l : Tubes) (hl : ∀ i, i ∈ l → i ∉ u) : unvisited u l = u := by
        induction l with
        | nil => rfl
        | cons a t ih =>
          have no : a ∉ u := hl a (by simp)
          have drop : ∀ s : Tubes, a ∉ s → dropId a s = s := by
            intro s
            induction s with
            | nil => simp [dropId]
            | cons b t ih =>
              intro h
              simp only [List.mem_cons,not_or] at h
              simp [dropId,h.1,ih h.2]
          rw [unvisited,drop u no]
          exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      rw [same (g.legs v) (fun i hi iu => ne ⟨i,hi,iu⟩)] at gain
      omega
    · obtain ⟨dd,rem,_⟩ := removal (l := g.legs v) du
      obtain ⟨i,hi,hu⟩ := ih dd w h
      exact ⟨i,hi,((rem i).mp hu).1⟩

theorem unique (tr : Tree g u vs) (du : distinct u) : distinct vs := by
  induction tr with
  | done => exact True.intro
  | @grow v u vs _ _ _ tail ih =>
    obtain ⟨dd,rem,_⟩ := removal (l := g.legs v) du
    refine ⟨?_,ih dd⟩
    intro hv
    obtain ⟨i,hi,hu⟩ := fresh tail dd v hv
    exact ((rem i).mp hu).2 hi

-- 把任意类型的图标号成下游的自然数编号。不使用有限集库。
variable {A T : Type}

def Joined (arms : A → List T) (K : A → Prop) : Prop :=
  ∀ f : T → Prop, (∀ a, K a → Flat f (arms a)) → ∀ x y, f x → f y

def Cuts (arms : A → List T) (K : A → Prop) : Prop :=
  ∀ a, K a → ∀ i, i ∈ arms a → ∃ f : T → Prop,
    (∀ b, K b → b ≠ a → Flat f (arms b)) ∧
    (∀ j, j ∈ arms a → (f j ↔ j = i))

structure Chart (arms : A → List T) (root : T) (g : Net) (u : Tubes) where
  hub : A → Nat
  pipe : T → Nat
  hubInj : ∀ ⦃a b⦄, hub a = hub b → a = b
  pipeInj : ∀ ⦃x y⦄, pipe x = pipe y → x = y
  known : ∀ v, (g.legs v).length = 4 → ∃ a, hub a = v
  legs : ∀ a, g.legs (hub a) = (arms a).map pipe
  all : ∀ i, i ∈ u → ∃ x, pipe x = i
  left : ∀ x, pipe x ∈ u ↔ x ≠ root
  unique : distinct u

variable {arms : A → List T} {root : T} {K : A → Prop}

namespace Chart
variable (d : Chart arms root g u)

theorem mem (a : A) (i : Nat) : i ∈ g.legs (d.hub a) ↔ ∃ t, t ∈ arms a ∧ d.pipe t = i := by
  rw [d.legs,List.mem_map]

theorem incident {a : A} {i : T} (h : i ∈ arms a) : d.pipe i ∈ g.legs (d.hub a) :=
  (d.mem _ _).mpr ⟨i,h,rfl⟩

theorem cuts (tr : Tree g u vs) : Cuts arms (fun a => d.hub a ∈ vs) := by
  intro a ha i hi
  obtain ⟨f,_,flat,single⟩ := separate tr d.unique (d.hub a) ha (d.pipe i) (d.incident hi)
  refine ⟨fun x => f (d.pipe x), ?_, ?_⟩
  · intro b hb ne x hx y hy
    exact flat _ hb (fun e => ne (d.hubInj e)) _ (d.incident hx) _ (d.incident hy)
  · intro j hj
    exact (single _ (d.incident hj)).trans ⟨fun h => d.pipeInj h,fun e => e ▸ rfl⟩

theorem spread (tr : Tree g u vs) (f : T → Prop) (fr : f root)
    (flat : ∀ a, d.hub a ∈ vs → Flat f (arms a)) : ∀ y, f y := by
  let p := fun i => ∀ t, d.pipe t = i → f t
  have lift : ∀ x, p (d.pipe x) ↔ f x := by
    intro x
    exact ⟨fun h => h x rfl,fun h t ht => (d.pipeInj ht).symm ▸ h⟩
  have all : ∀ i, p i := by
    apply covered tr d.unique p
    · intro i hi t ht
      have eq : t = root := Classical.byContradiction (fun ne => hi (ht ▸ (d.left t).mpr ne))
      exact eq.symm ▸ fr
    · intro v hv x hx y hy
      obtain ⟨a,rfl⟩ := d.known v (four_legs tr v hv)
      obtain ⟨x,hu,rfl⟩ := (d.mem a _).mp hx
      obtain ⟨y,hv2,rfl⟩ := (d.mem a _).mp hy
      exact (lift x).trans ((flat a hv x hu y hv2).trans (lift y).symm)
  exact fun y => all (d.pipe y) y rfl

theorem joined (tr : Tree g u vs) : Joined arms (fun a => d.hub a ∈ vs) := by
  intro f flat x y hx
  by_cases fr : f root
  · exact d.spread tr f fr flat y
  · have bad := d.spread tr (fun i => ¬ f i) fr
      (fun a ha i hi j hj => not_congr (flat a ha i hi j hj)) x
    exact False.elim (bad hx)

theorem order (connected : Joined arms K) (four : ∀ a, (arms a).length = 4)
    (as : List A) (sel : ∀ a, a ∈ as ↔ K a) (budget : 3*as.length ≤ u.length) :
    ∃ ws, Tree g u ws ∧ ws.length = as.length ∧ (∀ a, d.hub a ∈ ws ↔ K a) := by
  let vs := as.map d.hub
  have len : vs.length = as.length := List.length_map _ _
  have leg : ∀ v, v ∈ vs → (g.legs v).length = 4 := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
    rw [d.legs,List.length_map,four]
  have cv : Covered g u vs := by
    intro f seed flat i
    by_cases hi : i ∈ u
    · obtain ⟨t,rfl⟩ := d.all i hi
      apply connected (fun x => f (d.pipe x)) _ root t
      · exact seed _ (fun z => ((d.left _).mp z) rfl)
      · intro a ha x hx y hy
        have hm : d.hub a ∈ vs := List.mem_map.mpr ⟨a,(sel a).mpr ha,rfl⟩
        exact flat _ hm _ (d.incident hx) _ (d.incident hy)
    · exact seed _ hi
  obtain ⟨ws,tr,sw,mem⟩ := order_aux _ len d.unique leg cv (by omega)
  refine ⟨ws,tr,sw.trans len,?_⟩
  intro a
  rw [mem,←sel]
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    exact d.hubInj e ▸ hb
  · exact fun ha => List.mem_map.mpr ⟨a,ha,rfl⟩

end Chart
end CutTree

