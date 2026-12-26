-- 分开横步同属一个顶点的极大连续组。每个组恰可选择该顶点的所有行的任一排列。
import LoopVerticalFactor
namespace LoopLock.Counting
open LoopLock.Normal
variable {vs pi rows rs a t : List Int} {own : Int → Int} {cap : Nat} {u : Int}

theorem block_length (bundle : Bundle cap own vs rows) (d : distinct vs) (dr : distinct rows)
    (m : u∈vs) : (block rows own u).length=cap := by
  induction bundle with
  | nil => contradiction
  | @cons i is xs ys len fixed tail ih =>
    obtain ⟨dx,dy,_⟩ := distinct_cat.mp dr
    rcases List.mem_cons.mp m with e|e
    · subst u
      have z : Order xs (block (xs++ys) own i) := by
        refine ⟨diff_block dr _ _,?_⟩
        intro r
        rw [mem_block,mem_cat]
        constructor
        · rintro ⟨h,b⟩
          exact h.resolve_right (fun w => d.1 (b ▸ tail.mem _ w))
        · exact fun h => ⟨Or.inl h,fixed _ h⟩
      exact (z.len dx).trans len
    · have ne : u≠i := fun a => d.1 (a ▸ e)
      have z : Order (block ys own u) (block (xs++ys) own u) := by
        refine ⟨diff_block dr _ _,?_⟩
        intro r
        rw [mem_block,mem_cat,mem_block]
        constructor
        · rintro ⟨h,b⟩
          exact ⟨h.resolve_left (fun w => ne (b.symm.trans (fixed _ w))),b⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      exact (z.len (diff_block dy _ _)).trans (ih d.2 dy e)

theorem unsquash (h : squash (rs.map own)=u::pi) :
    ∃ a t, rs=a++t ∧ (∀ i, i∈a → own i=u) ∧ squash (t.map own)=pi := by
  induction rs with
  | nil => simp [squash] at h
  | cons r rs ih =>
    rw [List.map_cons,squash] at h
    cases e : squash (rs.map own) with
    | nil =>
      rw [e] at h
      simp [prepend] at h
      obtain ⟨a,b⟩ := h
      exact ⟨[r],rs,rfl,by simpa using a,e.trans b⟩
    | cons j js =>
      rw [e] at h
      by_cases b : own r=j
      · simp [prepend,b] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨a,t,id,f,z⟩ := ih e
        refine ⟨r::a,t,by rw [id,List.cons_append],?_,z⟩
        intro i m
        rcases List.mem_cons.mp m with rfl|w
        · exact b
        · exact f i w
      · simp [prepend,b] at h
        exact ⟨[r],rs,rfl,by simpa using h.1,e.trans h.2⟩

theorem squash_join (h : squash (t.map own)=pi) (ne : u∉pi)
    (const : ∀ i, i∈a → own i=u) (p : a≠[]) : squash ((a++t).map own)=u::pi := by
  induction a with
  | nil => contradiction
  | cons r a ih =>
    rw [List.cons_append,List.map_cons,squash,const _ (List.mem_cons_self _ _)]
    by_cases e : a=[]
    · rw [e,List.nil_append,h]
      cases pi with
      | nil => rfl
      | cons j js =>
        have n : u≠j := fun d => ne (List.mem_cons.mpr (Or.inl d))
        simp [prepend,n]
    · rw [ih (fun i m => const i (List.mem_cons.mpr (Or.inr m))) e]
      simp [prepend]

def RowList (rows : List Int) (own : Int → Int) (pi rs : List Int) : Prop :=
  Order (unroll rows own pi) rs ∧ squash (rs.map own)=pi

theorem row_nil : RowList rows own [] rs ↔ rs=[] := by
  constructor
  · intro z
    exact List.eq_nil_of_length_eq_zero (z.1.len True.intro)
  · rintro rfl
    exact ⟨order_self True.intro,rfl⟩

theorem row_cons (dr : distinct rows) (d : distinct (u::pi))
    (pos : 0<(block rows own u).length) :
    RowList rows own (u::pi) rs ↔
      ∃ a, Order (block rows own u) a ∧ ∃ t, RowList rows own pi t ∧ rs=a++t := by
  constructor
  · rintro ⟨o,z⟩
    obtain ⟨a,t,rfl,f,e⟩ := unsquash z
    obtain ⟨da,dt,_⟩ := distinct_cat.mp o.diff
    have rest : ∀ r, r ∈ t → own r∈pi := by
      intro r m
      rw [←e,squash_mem]
      exact List.mem_map_of_mem own m
    refine ⟨a,⟨da,?_⟩,t,⟨⟨dt,?_⟩,e⟩,rfl⟩
    · intro r
      have b := o.members r
      rw [mem_cat,mem_unroll,List.mem_cons] at b
      rw [mem_block]
      constructor
      · exact fun m => ⟨(b.mp (Or.inl m)).1,f r m⟩
      · rintro ⟨m,c⟩
        exact (b.mpr ⟨m,Or.inl c⟩).resolve_right (fun w => d.1 (c ▸ rest r w))
    · intro r
      have b := o.members r
      rw [mem_cat,mem_unroll,List.mem_cons] at b
      rw [mem_unroll]
      constructor
      · exact fun m => ⟨(b.mp (Or.inr m)).1,rest r m⟩
      · rintro ⟨m,c⟩
        exact (b.mpr ⟨m,Or.inr c⟩).resolve_left (fun w => d.1 (f r w ▸ c))
  · rintro ⟨a,l,t,⟨o,e⟩,rfl⟩
    have f := fun r (m : r∈a) => (mem_block.mp ((l.members _).mp m)).2
    have nonempty : a≠[] := by
      have g := l.len (diff_block dr own u)
      intro b
      rw [b,List.length_nil] at g
      omega
    refine ⟨⟨distinct_cat.mpr ⟨l.diff,o.diff,?_⟩,?_⟩,squash_join e d.1 f nonempty⟩
    · intro r m v
      exact d.1 (f r m ▸ (mem_unroll.mp ((o.members _).mp v)).2)
    · intro r
      rw [unroll,mem_cat,mem_cat,l.members,o.members]

end LoopLock.Counting

namespace LoopLock.Counting
open LoopLock.Normal
variable {vs pi rows rs : List Int} {own : Int → Int} {cap : Nat}

theorem row_count (dr : distinct rows) (d : distinct pi) (p : 0<cap)
    (size : ∀ u, u∈pi → (block rows own u).length=cap) :
    Counts (RowList rows own pi) ((fact cap)^pi.length) := by
  induction pi with
  | nil =>
    rw [List.length_nil,Nat.pow_zero]
    exact (Counts.single []).replace (fun _ => row_nil.symm)
  | cons u pi ih =>
    have h := size u (List.mem_cons_self _ _)
    have s := ih d.2 (fun i m => size i (List.mem_cons.mpr (Or.inr m)))
    have dx := diff_block dr own u
    have t := perm_size dx
    rw [h] at t
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    apply (t.combine (f:=fun a b => a++b) s ?_).replace
    · exact fun _ => (row_cons dr d (by omega)).symm
    · intro a b x y i j _ _ e
      exact List.append_inj e ((i.len dx).trans (j.len dx).symm)

def FixedRows (vs : List Int) (cap : Nat) (pi rs : List Int) : Prop :=
  Order (graphRows vs cap) rs ∧ squash (rs.map (graphOwn vs cap))=pi

theorem fixed_count (d : distinct vs) (p : 0<cap) (o : Order vs pi) :
    Counts (FixedRows vs cap pi) ((fact cap)^vs.length) := by
  have a : Bundle cap (graphOwn vs cap) vs (graphRows vs cap) := actual_bundle 0 cap vs
  have dr : distinct (graphRows vs cap) := marks_diff _ _
  have b := unroll_order a dr o
  have t := row_count dr o.diff p (own:=graphOwn vs cap)
    (fun i m => block_length a d dr ((o.members _).mp m))
  rw [o.len d] at t
  apply t.replace
  intro rs
  constructor
  · rintro ⟨z,e⟩
    exact ⟨⟨z.diff,fun r => (z.members r).trans (b.members r)⟩,e⟩
  · rintro ⟨z,e⟩
    exact ⟨⟨z.diff,fun r => (z.members r).trans (b.members r).symm⟩,e⟩

#print axioms row_count
#print axioms fixed_count
end LoopLock.Counting
