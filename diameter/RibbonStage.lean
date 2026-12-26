-- SPDX-License-Identifier: MIT
-- 把每次右移变为一组精确的 ArcNet.Plan 操作。
-- 先延长主动带，再把被动带北段与三个短带暂存，南段继续留给后续排程。
import RibbonSchedule
namespace Ribbon
open ArcNet ArcNet.Wire ArcNet.Wire.Site Marked DirectedTRVB

variable {A : Type}

-- 若该弧还含右侧未放的出现位置，它们在新装端口的出口之后。
def after [DecidableEq A] (p : Pair A) (x : Arc A) : Arc (Site A) :=
  if x = p.a then (top,true) else prior x

theorem after_trace [DecidableEq A] (p : Pair A) (x : Arc A) : Trace p x (after p x) := by
  unfold after
  split
  · subst x
    exact .afterA
  · exact .first _

theorem after_inj [DecidableEq A] (p : Pair A) : Injective (after p) := by
  intro x y eq
  unfold after at eq
  split at eq <;> split at eq
  · subst x; subst y; rfl
  · cases eq
  · cases eq
  · exact prior_inj eq

def delay [DecidableEq A] (p s : Pair A) : Pair (Site A) where
  a := after p s.a
  b := after p s.b
  ne := fun h => s.ne (after_inj p h)

def around [DecidableEq A] (p : Pair A) (l r : List (Pair A)) :=
  r.map (delay p) ++ (lead l ++ [])

theorem around_ok [DecidableEq A] (p : Pair A) (l r : List (Pair A)) :
    Routed p (l ++ r) (around p l r) := by
  simp only [around,List.append_nil]
  constructor
  · intro x hx
    rcases mem_plus.mp hx with hl | hr
    · obtain ⟨s,hs,rt⟩ := (lead_routed p l).1 _ hl
      exact ⟨s,mem_plus.mpr (Or.inr hs),rt⟩
    · exact ⟨delay p x,mem_plus.mpr (Or.inl (List.mem_map.mpr ⟨_,hr,rfl⟩)),
        after_trace _ _,after_trace _ _⟩
  · intro x hx
    rcases mem_plus.mp hx with hr | hl
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      exact ⟨y,mem_plus.mpr (Or.inr hy),after_trace _ _,after_trace _ _⟩
    · obtain ⟨s,hs,rt⟩ := (lead_routed p l).2 _ hl
      exact ⟨s,mem_plus.mpr (Or.inl hs),rt⟩

namespace Box
open ArcNet.Fork

def turn (s : Pair (Site (Site A))) := s.move flipRow flip_inj

def sendOn (ps : List (Pair (Site A))) :=
  (ps.map (fun r => r.move tag tag_inj)).map turn

def north (p : Pair (Site A)) := ((links p).take 4).map turn
def south (p : Pair (Site A)) := ((links p).drop 4).map turn

theorem north_len (p : Pair (Site A)) : (north p).length = 4 := rfl
theorem south_len (p : Pair (Site A)) : (south p).length = 1 := rfl

theorem carry_len (r : List (Pair (Site A))) : (sendOn r).length = r.length := by
  rw [sendOn,List.length_map,List.length_map]

theorem carry_join (l r : List (Pair (Site A))) :
    sendOn (l ++ r) = sendOn l ++ sendOn r := by
  simp [sendOn,List.map_append]

theorem front (p : Pair (Site A)) (q : List (Pair (Site A))) :
    vertical p q = (north p ++ south p) ++ sendOn q := by
  rw [vertical,more,List.map_append]
  rfl

theorem reshuffle (p : Pair (Site A)) (l r done : List (Pair (Site A))) :
    ∀ s, s ∈ vertical p (r ++ (l ++ done)) ↔
      s ∈ (sendOn r ++ ((sendOn l ++ south p) ++ (north p ++ sendOn done))) := by
  intro s
  simp only [front,carry_join,mem_plus]
  constructor
  · rintro ((hn|hs) | hr | hl | hd)
    · exact Or.inr (Or.inr (Or.inl hn))
    · exact Or.inr (Or.inl (Or.inr hs))
    · exact Or.inl hr
    · exact Or.inr (Or.inl (Or.inl hl))
    · exact Or.inr (Or.inr (Or.inr hd))
  · rintro (hr | (hl|hs) | hn | hd)
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr (Or.inl hl))
    · exact Or.inl (Or.inr hs)
    · exact Or.inl (Or.inl hn)
    · exact Or.inr (Or.inr (Or.inr hd))

end Box

-- 一个阶段的输出只记录实际构图参数和经证明的尺寸，方便递归组合。
structure Stage {A : Type} (g : Network A) (ps : List (Pair A)) (n t c : Nat) where
  T : Type
  eq : DecidableEq T
  net : Network T
  mark : A → T
  todo : List (Pair T)
  plan : Plan g ps net todo mark
  size : todo.length = n
  ties : plan.ties = t
  boxes : plan.columns = c

namespace Stage
variable {g : Network A} {ps : List (Pair A)}

def flush {B : Type} [DecidableEq B] {f : Network B} {φ : A → B}
    (front rest : List (Pair B)) (p : Plan g ps f (front ++ rest) φ) :
    Stage g ps rest.length (p.ties + front.length) p.columns :=
  match front with
  | [] => ⟨B,inferInstance,f,φ,rest,p,rfl,rfl,rfl⟩
  | x :: xs => by
    let u := p.tie (p := x) (r := xs ++ rest) (lead_routed _ _)
    let q := u.reorder (s := lead xs ++ lead rest) (by
      intro s
      simp [lead,List.map_append])
    let z := flush (lead xs) (lead rest) q
    have sz : (lead rest).length = rest.length := List.length_map _ _
    have t : q.ties + (lead xs).length = p.ties + (x::xs).length := by
      change p.ties + 1 + (lead xs).length = _
      rw [lead,List.length_map,List.length_cons]
      omega
    exact ⟨z.T,z.eq,z.net,z.mark,z.todo,z.plan,z.size.trans sz,z.ties.trans t,z.boxes⟩
termination_by front.length
decreasing_by
  change (lead xs).length < (x::xs).length
  simp [lead]

open Box
def stretch {B : Type} [DecidableEq B] {f : Network (Site B)} {φ : A → Site B}
    (l r done : List (Pair (Site B))) (p : Plan g ps f (r ++ (l ++ done)) φ) :
    Stage g ps (l.length + r.length) (p.ties + done.length + 4 * r.length)
      (p.columns + r.length) :=
  match r with
  | [] => by
    let q := p.reorder (s := done ++ l) (by
      intro s
      simp only [List.nil_append,mem_plus,or_comm])
    let z := flush done l q
    exact ⟨z.T,z.eq,z.net,z.mark,z.todo,z.plan,z.size,z.ties,z.boxes⟩
  | x :: xs => by
    let u := p.cross (p := x) (r := xs ++ (l ++ done))
    let q := u.reorder (reshuffle x l xs done)
    let z := stretch (sendOn l ++ south x) (sendOn xs) (north x ++ sendOn done) q
    have sz : (sendOn l ++ south x).length + (sendOn xs).length =
        l.length + (x::xs).length := by
      rw [List.length_append,south_len,carry_len,carry_len,List.length_cons]
      omega
    have t : q.ties + (north x ++ sendOn done).length + 4 * (sendOn xs).length =
        p.ties + done.length + 4 * (x :: xs).length := by
      have eq : q.ties = p.ties := rfl
      rw [eq,List.length_append,north_len,carry_len,carry_len,List.length_cons]
      omega
    have c : q.columns + (sendOn xs).length = p.columns + (x :: xs).length := by
      have eq : q.columns = p.columns + 1 := rfl
      rw [eq,carry_len,List.length_cons]
      omega
    exact ⟨z.T,z.eq,z.net,z.mark,z.todo,z.plan,z.size.trans sz,z.ties.trans t,z.boxes.trans c⟩
termination_by r.length
decreasing_by
  change (sendOn xs).length < (x::xs).length
  rw [carry_len,List.length_cons]
  omega


def phase {B : Type} [DecidableEq B] {f : Network B} {φ : A → B}
    (l r : List (Pair B)) (x : Pair B) (p : Plan g ps f (l ++ x::r) φ) :
    Stage g ps (l.length + r.length) (p.ties + 1 + 4 * r.length)
      (p.columns + r.length) := by
  let u := p.reorder (s := x :: (l ++ r)) (by
    intro y
    simp only [mem_plus,List.mem_cons,or_left_comm])
  let q := u.tie (around_ok x l r)
  let z := stretch (lead l) (r.map (delay x)) [] q
  have sz : (lead l).length + (r.map (delay x)).length = l.length + r.length := by
    rw [lead,List.length_map,List.length_map]
  have t : q.ties + (0 : Nat) + 4 * (r.map (delay x)).length = p.ties + 1 + 4 * r.length := by
    rw [List.length_map]
    rfl
  have c : q.columns + (r.map (delay x)).length = p.columns + r.length := by
    rw [List.length_map]
    rfl
  exact ⟨z.T,z.eq,z.net,z.mark,z.todo,z.plan,z.size.trans sz,z.ties.trans t,z.boxes.trans c⟩

structure Split {B : Type} (xs : List B) (i j : Nat) where
  left : List B
  pivot : B
  right : List B
  exact : xs = left ++ pivot :: right
  lsize : left.length = i
  rsize : right.length = j

def sectionAt {B : Type} (xs : List B) (i j : Nat) (size : xs.length = i + j + 1) :
    Split xs i j :=
  match xs, i with
  | [],_ => by simp at size
  | y::t,0 => ⟨[],y,t,rfl,rfl,by simp at size; exact size⟩
  | y::t,i+1 => by
    let cut := sectionAt t i j (by simp only [List.length_cons] at size; omega)
    exact ⟨y::cut.left,cut.pivot,cut.right,congrArg (List.cons y) cut.exact,
      by rw [List.length_cons,cut.lsize],cut.rsize⟩

def start [DecidableEq A] (g : Network A) (ps todo : List (Pair A))
    (eq : ∀ x, x ∈ ps ↔ x ∈ todo) (n : Nat) (size : todo.length = n) :
    Stage g ps n 0 0 :=
  ⟨A,inferInstance,g,id,todo,Plan.start.reorder eq,size,rfl,rfl⟩

def run {t c : Nat} (s : Script) (ok : s.Valid) (z : Stage g ps s.lines t c) :
    Stage g ps 0 (t + s.lines + 4 * s.boxes) (c + s.boxes) :=
  match s with
  | .done => z
  | .place i j s => by
    letI := z.eq
    have len : z.todo.length = i + j + 1 := by
      rw [z.size,Script.lines,ok.2]
    let sp := sectionAt z.todo i j len
    let p := z.plan.reorder (s := sp.left ++ sp.pivot :: sp.right) (by
      intro a
      rw [←sp.exact])
    let u := phase sp.left sp.right sp.pivot p
    have size : sp.left.length + sp.right.length = s.lines :=
      by rw [sp.lsize,sp.rsize,ok.2]
    let u' : Stage g ps s.lines (p.ties + 1 + 4 * sp.right.length)
        (p.columns + sp.right.length) :=
      ⟨u.T,u.eq,u.net,u.mark,u.todo,u.plan,u.size.trans size,u.ties,u.boxes⟩
    let v := run s ok.1 u'
    have ties : p.ties + 1 + 4 * sp.right.length + s.lines + 4 * s.boxes =
        t + (Script.place i j s).lines + 4 * (Script.place i j s).boxes := by
      have h : p.ties = t := z.ties
      rw [h,sp.rsize,Script.lines,Script.boxes]
      omega
    have boxes : p.columns + sp.right.length + s.boxes = c + (Script.place i j s).boxes := by
      have h : p.columns = c := z.boxes
      rw [h,sp.rsize,Script.boxes]
      omega
    exact ⟨v.T,v.eq,v.net,v.mark,v.todo,v.plan,v.size,v.ties.trans ties,v.boxes.trans boxes⟩

def complete {t c : Nat} (z : Stage g ps 0 t c) : Plan.Done g ps :=
  ⟨z.T,z.eq,z.net,z.mark,z.plan.reorder (s := []) (by
    intro x
    have h := z.size
    cases e : z.todo with
    | nil => rfl
    | cons y r => rw [e,List.length_cons] at h; contradiction)⟩

theorem complete_size {t c : Nat} (z : Stage g ps 0 t c) :
    z.complete.plan.ties = t ∧ z.complete.plan.columns = c := ⟨z.ties,z.boxes⟩

end Stage

def install [DecidableEq A] (g : Network A) (ps todo : List (Pair A))
    (eq : ∀ x, x ∈ ps ↔ x ∈ todo) (s : Script) (ok : s.Valid)
    (size : todo.length = s.lines) : Plan.Done g ps :=
  (Stage.run s ok (Stage.start g ps todo eq s.lines size)).complete

theorem installed [DecidableEq A] (g : Network A) (ps todo : List (Pair A))
    (eq : ∀ x, x ∈ ps ↔ x ∈ todo) (s : Script) (ok : s.Valid)
    (size : todo.length = s.lines) :
    let q := install g ps todo eq s ok size
    q.plan.ties = s.lines + 4 * s.boxes ∧ q.plan.columns = s.boxes := by
  simpa only [install,Nat.zero_add] using
    Stage.complete_size (Stage.run s ok (Stage.start g ps todo eq s.lines size))

end Ribbon

