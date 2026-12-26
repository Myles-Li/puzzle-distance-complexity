-- SPDX-License-Identifier: MIT
import MDSplice
import MDVUnique

/-!
固定端口序列和各单元分段表时，可直接打印全局带标签步表。
计数对象为列表递归中处理的表项。连接加一条记录，取表按单元号
随机访问。输入为已给出的端口日志和分段表，不把这些输入的产生计入。
-/
namespace MDJoin
open MDVisit
namespace Tape
set_option maxHeartbeats 1200000
variable {I : Type} [DecidableEq I] {i j : I} {cs e past : Log I}
  {x y z : Cell} {w : Word} {p : Piece} {D : Dock I}

abbrev Plans (I : Type) := I → List Word

structure Meter (A : Type) where
  out : A
  time : Nat

/-- 扫描已访问的端口编号，得到本单元已消耗的分段数。 -/
def seen (i : I) : Log I → Meter Nat
  | [] => ⟨0,1⟩
  | (j,_)::l =>
    let r := seen i l
    ⟨if j=i then r.out+1 else r.out, r.time+1⟩

theorem seen_bound (i : I) (l : Log I) :
    (seen i l).out≤l.length ∧ (seen i l).time=l.length+1 := by
  induction l with
  | nil => simp [seen]
  | cons h l ih =>
    obtain ⟨j,t⟩ := h
    simp only [seen,List.length_cons]
    split <;> omega

def fetch : Nat → List Word → Meter Word
  | _, [] => ⟨[],1⟩
  | 0,w::_ => ⟨w,1⟩
  | n+1,_::ws =>
    let r := fetch n ws
    ⟨r.out,r.time+1⟩

theorem fetch_spec (n : Nat) (ws : List Word) :
    (fetch n ws).out=(ws.drop n).headD [] ∧ (fetch n ws).time≤n+1 := by
  induction n generalizing ws with
  | zero => cases ws <;> simp [fetch,List.headD]
  | succ n ih =>
    cases ws with
    | nil => simp [fetch,List.headD]
    | cons w ws =>
      simp only [fetch,List.drop_succ_cons]
      exact ⟨(ih ws).1,Nat.succ_le_succ (ih ws).2⟩

/-- 一次把分段内各步贴上单元号，直接接到后段。 -/
def prepend (i : I) : Word → Meter (Log I) → Meter (Log I)
  | [],tail => ⟨tail.out,tail.time+1⟩
  | h::w,tail =>
    let r := prepend i w tail
    ⟨(i,h)::r.out,r.time+1⟩

theorem prepend_spec (i : I) (w : Word) (r : Meter (Log I)) :
    (prepend i w r).out=paint i w++r.out ∧
    (prepend i w r).time=r.time+w.length+1 := by
  induction w with
  | nil => simp [prepend,paint]
  | cons h w ih =>
    simp only [prepend,ih.1,ih.2,List.length_cons,paint,List.map_cons,List.cons_append]
    simp [paint,Nat.add_assoc]

def applyAll (P : Plans I) (past : Log I) : Log I → Meter (Log I)
  | [] => ⟨[],1⟩
  | (i,t)::cs =>
    let pos := seen i past
    let read := fetch pos.out (P i)
    let r := prepend i read.out (applyAll P ((i,t)::past) cs)
    ⟨r.out,r.time+pos.time+read.time+2⟩

def shift (P : Plans I) (past : Log I) : Plans I :=
  fun i => (P i).drop (seen i past).out

theorem shift_zero (P : Plans I) : shift P []=P := by
  funext i; simp [shift,seen]

theorem skip_one (ws : List Word) (n : Nat) :
    ws.drop (n+1) = (ws.drop n).drop 1 := by
  induction n generalizing ws with
  | zero => rfl
  | succ n ih => cases ws with
    | nil => simp
    | cons w ws => exact ih ws

theorem shift_take (P : Plans I) (past : Log I) (i : I) (t : Cell×Cell) :
    shift P ((i,t)::past) i = (shift P past i).drop 1 := by
  simp only [shift,seen,if_pos rfl]; exact skip_one _ _

theorem shift_skip (P : Plans I) (past : Log I) (t : Cell×Cell) (ne : i≠j) :
    shift P ((i,t)::past) j = shift P past j := by
  simp [shift,seen,ne]

theorem apply_cons (P : Plans I) (past : Log I) (i : I) (t : Cell×Cell) (cs : Log I) :
    (applyAll P past ((i,t)::cs)).out =
    paint i ((shift P past i).headD []) ++ (applyAll P ((i,t)::past) cs).out := by
  simp only [applyAll,(prepend_spec _ _ _).1,(fetch_spec _ _).1,shift]


/-- 单独计量三次列表递归和每次取表、递进。 -/
theorem measured (P : Plans I) (past cs : Log I) :
    (applyAll P past cs).time ≤
      (2*(past.length+cs.length)+5)*cs.length+(applyAll P past cs).out.length+1 := by
  induction cs generalizing past with
  | nil => simp [applyAll]
  | cons h cs ih =>
    obtain ⟨i,t⟩ := h
    have rec := ih ((i,t)::past)
    rw [List.length_cons,Nat.succ_add] at rec
    let w := (fetch (seen i past).out (P i)).out
    let r := applyAll P ((i,t)::past) cs
    have f : (fetch (seen i past).out (P i)).time ≤ past.length+1 :=
      Nat.le_trans (fetch_spec _ _).2 (Nat.succ_le_succ (seen_bound _ _).1)
    have cat : (paint i w ++ r.out).length=w.length+r.out.length := by
      simp [paint]
    rw [List.length_cons,Nat.mul_succ,applyAll]
    change (prepend i w r).time + (seen i past).time
      + (fetch (seen i past).out (P i)).time + 2 ≤ _ + (prepend i w r).out.length + 1
    rw [(prepend_spec _ _ _).2,(seen_bound _ _).2,(prepend_spec _ _ _).1,cat,
      ←Nat.add_assoc past.length cs.length 1]
    change r.time ≤ (2*(past.length+cs.length+1)+5)*cs.length + r.out.length + 1 at rec
    omega

def produce (P : Plans I) (cs : Log I) := (applyAll P [] cs).out

theorem bound (P : Plans I) (cs : Log I) :
    (applyAll P [] cs).time ≤ (2*cs.length+5)*cs.length+(produce P cs).length+1 := by
  simpa only [List.length_nil,Nat.zero_add] using measured P [] cs

theorem play_aux (P : Plans I) (past : Log I)
    (trail : Trail x (edges cs) y)
    (ready : ∀ i, Visits (D.part i) (select i cs) (shift P past i)) :
    D.Splice x cs y (applyAll P past cs).out ∧
    ∀ i, select i (applyAll P past cs).out=join (shift P past i) := by
  induction cs generalizing x past with
  | nil =>
    cases trail
    refine ⟨.stop,?_⟩
    intro i
    have v := ready i
    rw [select] at v
    generalize shift P past i=words at *
    cases v
    rfl
  | cons h cs ih =>
    obtain ⟨i,u,v⟩ := h
    change Trail x ((u,v)::edges cs) y at trail
    cases trail with
    | cons tail =>
      have now := ready i
      rw [select,if_pos rfl] at now
      generalize eq : shift P past i=words at now
      cases now with
      | @cons _ _ w _ ws enter route later =>
        have next (j : I) :
            Visits (D.part j) (select j cs) (shift P ((i,x,v)::past) j) := by
          by_cases same : i=j
          · subst j
            rw [shift_take,eq]
            exact later
          rw [shift_skip _ _ _ same]
          have h := ready j
          rw [select,if_neg same] at h
          exact h
        obtain ⟨s,r⟩ := ih _ tail next
        rw [apply_cons,eq]
        refine ⟨.part enter route s,?_⟩
        intro j
        rw [select_app,pick_paint,r]
        by_cases same : i=j
        · subst j
          rw [shift_take,eq,if_pos rfl]
          rfl
        rw [shift_skip _ _ _ same,if_neg same]; rfl

theorem play (P : Plans I) (trail : Trail x (edges cs) y)
    (ready : ∀ i, Visits (D.part i) (select i cs) (P i)) :
    D.Splice x cs y (produce P cs) ∧ ∀ i, select i (produce P cs)=join (P i) := by
  have h := play_aux (D:=D) P [] trail
  rw [shift_zero] at h
  exact h ready


/-- 分割点可由实际空格经过的核心格复原。 -/
def capture (D : Dock I) (e : Log I) : Plans I :=
  fun i => chunks (D.part i) (select i e)

theorem recorded (v : Visit (D.part i) x w y) (r : Log I) :
    capture D (paint i w++r) i=w::capture D r i := by
  unfold capture
  rw [select_app,pick_paint,if_pos rfl,v.chunks_append]

theorem recorded_other (ne : i≠j) (w : Word) (r : Log I) :
    capture D (paint i w++r) j=capture D r j := by
  unfold capture
  rw [select_app,pick_paint,if_neg ne]; rfl

theorem reconstruct_aux (sp : D.Splice x cs y e) (P : Plans I)
    (same : shift P past=capture D e) : (applyAll P past cs).out=e := by
  induction sp generalizing past with
  | stop => rfl
  | @part a b _c i v l r _ route _ ih =>
    have tail : shift P ((i,a,b)::past)=capture D r := by
      funext j
      by_cases eq : i=j
      · subst j
        rw [shift_take,same,recorded route]
        rfl
      rw [shift_skip _ _ _ eq,same,recorded_other eq]
    rw [apply_cons,same,recorded route,ih tail]
    rfl

theorem reconstruct (sp : D.Splice x cs y e) :
    produce (capture D e) cs=e :=
  reconstruct_aux sp (capture D e) (shift_zero _)

def Compiler (D : Dock I) (write : I → Word → List Word) :=
  ∀ i c parts, Visits (D.part i) c parts → Valid (D.part i) (join parts) → parts=write i c

def table (write : I → Word → List Word) (cs : Log I) : Plans I :=
  fun i => write i (select i cs)

theorem collected {write : I → Word → List Word} (law : Compiler D write)
    (sp : D.Splice x cs y e) (strict : Dock.each D.init false e) :
    capture D e = table write cs := by
  funext i
  obtain ⟨parts,v,eq⟩ := sp.summary i
  have ok := strict i
  rw [eq] at ok
  rw [capture,eq,v.chunks_join]
  exact law i _ _ v ⟨v.shape,ok⟩

theorem recover {write : I → Word → List Word} (law : Compiler D write)
    (sp : D.Splice x cs y e) (strict : Dock.each D.init false e) :
    produce (table write cs) cs=e := by
  rw [←collected law sp strict]
  exact reconstruct sp

theorem unique {write : I → Word → List Word} {r : Log I} (law : Compiler D write)
    (a : D.Splice x cs y e) (b : D.Splice x cs y r)
    (u : Dock.each D.init false e) (v : Dock.each D.init false r) : e=r :=
  (recover law a u).symm.trans (recover law b v)

#print axioms play
#print axioms bound
#print axioms reconstruct
#print axioms unique


end Tape
end MDJoin
