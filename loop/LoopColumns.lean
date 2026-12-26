-- 一段最短竖步的全部选择恰按所有发生变位的列作排列，方向由两端决定。
import LoopCount
namespace LoopLock.Counting
open LoopLock.Normal Step
variable {n : Int} {x y : Int → Int} {v : Word} {cs : List Int}

def changes (x y : Int → Int) : Nat → List Int
  | 0 => []
  | k+1 => if x k=y k then changes x y k else (k : Int)::changes x y k

theorem changes_mem (x y : Int → Int) (k : Nat) (c : Int) :
    c ∈ changes x y k ↔ 0≤c ∧ c<(k : Int) ∧ x c≠y c := by
  induction k with
  | zero => simp [changes]; omega
  | succ k ih =>
    rw [changes]
    split
    · rw [ih]
      constructor
      · intro a; exact ⟨a.1,by omega,a.2.2⟩
      · rintro ⟨a,b,d⟩
        have q : c ≠ (k:Int) := by intro e; subst c; contradiction
        exact ⟨a,by omega,d⟩
    · rw [List.mem_cons,ih]
      constructor
      · rintro (e|⟨a,b,d⟩)
        · subst c; exact ⟨by omega,by omega,by assumption⟩
        · exact ⟨a,by omega,d⟩
      · rintro ⟨a,b,d⟩
        by_cases e : c=(k:Int)
        · exact Or.inl e
        · exact Or.inr ⟨a,by omega,d⟩

theorem changes_diff (x y : Int → Int) (k : Nat) : distinct (changes x y k) := by
  induction k with
  | zero => exact True.intro
  | succ k ih =>
    rw [changes]
    split
    · exact ih
    · exact ⟨fun t => Int.lt_irrefl _ ((changes_mem _ _ _ _).mp t).2.1,ih⟩

theorem changes_len (bx : binary x) (by' : binary y) (k : Nat) :
    ((changes x y k).length : Int)=total k (fun c => norm (x c-y c)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [changes,total]
    rcases bx k with h|h <;> rcases by' k with z|z <;>
      simp [h,z,norm] at ih ⊢ <;> omega

def column : Step → Int
  | H _ _ => 0
  | V c _ => c

def adjust (x y : Int → Int) (c : Int) : Step := V c (decide (x c < y c))

theorem read_adjust (x y : Int → Int) (cs : List Int) :
    (cs.map (adjust x y)).map column=cs := by
  change List.map column (List.map (adjust x y) cs)=cs
  rw [List.map_map]
  exact List.map_id _

theorem occurs {d : Bool} {c : Int} (m : V c d ∈ v) (n : Int) :
    1≤cost n c v ∧ (cost n c v=1 → vy n c v=unit d) := by
  obtain ⟨a,b,rfl⟩ := split_step m
  have u := vy_bound n c a
  have t := vy_bound n c b
  simp [cost_append,cost,hit,vy_append,vy,dy]
  omega

theorem vertical_mem (t : Vertical v) (c : Int) : c∈v.map column ↔ ∃ d, V c d∈v := by
  constructor
  · intro a
    obtain ⟨s,m,e⟩ := List.mem_map.mp a
    subst c
    cases s with
    | H i d => exact False.elim (t i d m)
    | V j d => exact ⟨d,m⟩
  · rintro ⟨d,m⟩
    exact List.mem_map_of_mem column m

theorem vertical_diff (t : Vertical v) (cheap : ∀ c, 0≤c → c<n → cost n c v≤1)
    (l : Legal n v) : distinct (v.map column) := by
  induction v with
  | nil => exact True.intro
  | cons s v ih =>
    cases s with
    | H i d => exact False.elim (t i d (List.mem_cons_self _ _))
    | V j d =>
      have tv : Vertical v := fun i b m => t i b (List.mem_cons.mpr (Or.inr m))
      have lv : Legal n v :=
        ⟨fun i b m => l.row i b (List.mem_cons.mpr (Or.inr m)),
         fun i b m => l.col i b (List.mem_cons.mpr (Or.inr m))⟩
      refine ⟨?_,ih tv ?_ lv⟩
      · intro m
        obtain ⟨b,z⟩ := (vertical_mem tv j).mp m
        have a := (occurs z n).1
        have u := l.col j d (List.mem_cons_self _ _)
        have q := cheap j u.1 u.2
        simp [cost,hit] at q
        omega
      · intro c p q
        have a := cheap c p q
        rw [cost,hit] at a
        split at a <;> omega

theorem vertical_cost (t : Vertical v) (l : Legal n v) (d : distinct (v.map column))
    (c : Int) (p : 0≤c) (q : c<n) :
    cost n c v=if c∈v.map column then 1 else 0 := by
  rw [←isum_indicator d]
  clear d
  induction v with
  | nil => rfl
  | cons s v ih =>
    cases s with
    | H i b => exact False.elim (t i b (List.mem_cons_self _ _))
    | V j b =>
      have tv : Vertical v := fun i d m => t i d (List.mem_cons.mpr (Or.inr m))
      have lv : Legal n v :=
        ⟨fun i d m => l.row i d (List.mem_cons.mpr (Or.inr m)),
         fun i d m => l.col i d (List.mem_cons.mpr (Or.inr m))⟩
      have u := l.col j b (List.mem_cons_self _ _)
      simp [cost,hit,Int.emod_eq_of_lt p q,Int.emod_eq_of_lt u.1 u.2,ih tv lv,
        List.map_cons,isum,column,eq_comm (a:=c) (b:=j)]

end LoopLock.Counting

namespace LoopLock.Counting
open LoopLock.Normal Step
variable {n : Int} {x y : Int → Int} {v : Word} {cs : List Int}

def Gap (n : Int) (x y : Int → Int) (v : Word) := Legal n v ∧ Straight n x y v

theorem Gap.coded (h : Gap n x y v) (hn : 0<n) (bx : binary x) (by' : binary y) :
    Order (changes x y n.toNat) (v.map column) ∧
      v=(v.map column).map (adjust x y) := by
  have nonneg := Int.toNat_of_nonneg (Int.le_of_lt hn)
  have cheap : ∀ c, 0≤c → c<n → cost n c v≤1 := by
    intro c p q
    rw [(h.2.2 c p q).2]
    rcases bx c with a|a <;> rcases by' c with b|b <;> simp [a,b,norm]
  have diff := vertical_diff h.2.1 cheap h.1
  have dirs : ∀ c d, V c d ∈ v → d=decide (x c < y c) := by
    intro c d m
    have l := h.1.col _ _ m
    have t := occurs m n
    have eq := t.2 (Int.le_antisymm (cheap c l.1 l.2) t.1)
    have w := (h.2.2 c l.1 l.2).1
    rw [eq] at w
    cases d
    · simp [unit] at w; simp; omega
    · simp [unit] at w; simp; omega
  constructor
  · refine ⟨diff,?_⟩
    intro c
    rw [changes_mem]
    constructor
    · intro a
      obtain ⟨d,m⟩ := (vertical_mem h.2.1 _).mp a
      have p := h.1.col _ _ m
      have e := (h.2.2 c p.1 p.2).2
      have t := (occurs m n).1
      refine ⟨p.1,by omega,?_⟩
      intro z
      simp [z,norm] at e
      omega
    · rintro ⟨p,q,ne⟩
      have lt : c<n := by omega
      have e := (h.2.2 c p lt).2
      rw [vertical_cost h.2.1 h.1 diff c p lt] at e
      by_cases a : c∈v.map column
      · exact a
      · rw [if_neg a,norm] at e
        split at e <;> omega
  · have t := h.2.1
    clear h cheap diff
    induction v with
    | nil => rfl
    | cons s v ih =>
      cases s with
      | H i d => exact False.elim (t i d (List.mem_cons_self _ _))
      | V j d =>
        rw [List.map_cons,List.map_cons]
        rw [List.cons.injEq]
        exact ⟨congrArg (V j) (dirs j d (List.mem_cons_self _ _)),
          ih (fun c b m => dirs _ _ (List.mem_cons.mpr (Or.inr m)))
            (fun i b m => t _ _ (List.mem_cons.mpr (Or.inr m)))⟩

theorem gap_of_order (hn : 0<n) (o : Order (changes x y n.toNat) cs) (bx : binary x) (by' : binary y) :
    Gap n x y (cs.map (adjust x y)) := by
  have nonneg := Int.toNat_of_nonneg (Int.le_of_lt hn)
  have t : Vertical (cs.map (adjust x y)) := by
    intro i b h
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    contradiction
  have l : Legal n (cs.map (adjust x y)) := by
    refine ⟨fun i b m => False.elim (t i b m),?_⟩
    intro c d m
    obtain ⟨j,a,e⟩ := List.mem_map.mp m
    have eq := (V.inj e).1
    subst j
    have h := (changes_mem _ _ _ _).mp ((o.members c).mp a)
    omega
  refine ⟨l,t,?_⟩
  intro c p q
  have a := vertical_cost t l (by rw [read_adjust]; exact o.diff) c p q
  rw [read_adjust] at a
  by_cases m : c∈cs
  · rw [if_pos m] at a
    have e := (changes_mem _ _ _ _).mp ((o.members c).mp m)
    have h : V c (decide (x c<y c)) ∈ cs.map (adjust x y) := List.mem_map_of_mem (adjust x y) m
    have z := (occurs h n).2 a
    rw [z,a]
    rcases bx c with r|r <;> rcases by' c with s|s <;> simp [r,s,unit,norm] at e ⊢
  · rw [if_neg m] at a
    have e : x c=y c := by
      by_cases e : x c=y c
      · exact e
      · exact False.elim (m ((o.members c).mpr ((changes_mem _ _ _ _).mpr ⟨p,by omega,e⟩)))
    have h := vy_bound n c (cs.map (adjust x y))
    have z : vy n c (cs.map (adjust x y))=0 := by omega
    simp [e,a,z,norm]

theorem Gap.length (h : Gap n x y v) (hn : 0<n) (bx : binary x) (by' : binary y) :
    v.length=(delta n x y).toNat := by
  have l := (h.coded hn bx by').1.len (changes_diff _ _ _)
  rw [List.length_map] at l
  have e := changes_len bx by' n.toNat
  unfold delta; rw [← e,Int.toNat_ofNat,l]

theorem gap_count (hn : 0<n) (bx : binary x) (by' : binary y) :
    Counts (Gap n x y) (fact (delta n x y).toNat) := by
  have h := (perm_size (changes_diff x y n.toNat)).image (fun cs => cs.map (adjust x y))
    (fun cs ds _ _ e => by
      have u := congrArg (List.map column) e
      simp only [read_adjust] at u
      exact u)
  have e := changes_len bx by' n.toNat
  have len : (changes x y n.toNat).length=(delta n x y).toNat := by unfold delta; rw [←e,Int.toNat_ofNat]
  rw [len] at h
  apply h.replace
  intro v
  constructor
  · rintro ⟨cs,o,rfl⟩
    exact gap_of_order hn o bx by'
  · intro t
    exact ⟨_,t.coded hn bx by'⟩

#print axioms gap_count
end LoopLock.Counting
