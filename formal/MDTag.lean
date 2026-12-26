-- SPDX-License-Identifier: MIT
-- 每一步按它所移动的牌归到唯一单元。真实全局走法和各单元的局部走法可以双向拼接。
import MDDock
namespace MDJoin
open MDVisit MDScene
set_option maxHeartbeats 1000000
variable {I : Type} {x y z a b c : Cell} {s t : Stock} {p : Piece}

abbrev Entry (I : Type) := I × (Cell × Cell)
abbrev Log (I : Type) := List (Entry I)
def edges (w : Log I) := w.map Prod.snd

def select [DecidableEq I] (i : I) : Log I → Word
  | [] => []
  | (j,e)::r => if j=i then e::select i r else select i r

theorem select_app [DecidableEq I] (i : I) (l r : Log I) :
    select i (l++r)=select i l ++ select i r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j,e⟩ := a
    by_cases h : j=i <;> simp [select,h,ih]

def ends (p : Piece) (x y : Cell) :=
  (x∈p.ins ∨ x∈p.core) ∧ (y∈p.outs ∨ y∈p.core)

def straight (p : Piece) (s : Stock) :=
  ∀ y z, (y,z)∈s → ∃ a, (a,z)∈p.tiles ∧ md a y+md y z=md a z

theorem straight.base (p : Piece) : straight p p.tiles := by
  intro y z m
  exact ⟨y,m,by simp [md]⟩

theorem zero (a b : Cell) : md a b=0 ↔ a=b := by
  constructor
  · intro e; unfold md at e; apply Prod.ext <;> omega
  intro e; simp [md,e]

theorem uniq_token (h : Fresh (s.map Prod.fst)) (m : (y,z)∈s)
    (k : (y,b)∈s) : z=b := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨off,clean⟩ := h
    rcases List.mem_cons.mp m with rfl|m0 <;> rcases List.mem_cons.mp k with eq|k0
    · exact congrArg Prod.snd eq.symm
    · exact False.elim (off (List.mem_map.mpr ⟨_,k0,rfl⟩))
    · subst a; exact False.elim (off (List.mem_map.mpr ⟨_,m0,rfl⟩))
    exact ih clean m0 k0

theorem triangle (p q r : Cell) : md p r≤md p q+md q r := by
  have along (i j k : Int) : (i-k).natAbs≤(i-j).natAbs+(j-k).natAbs := by omega
  have u := along p.1 q.1 r.1
  have v := along p.2 q.2 r.2
  unfold md
  omega

theorem symmet (p q : Cell) : md p q=md q p := by
  unfold md
  have f (a b : Int) : (a-b).natAbs=(b-a).natAbs := by omega
  rw [f p.1 q.1,f p.2 q.2]

theorem classify_step (well : Well p) (pre : straight p s) (hit : (y,z)∈s)
    (step : md x y=1) (less : md x z+1=md y z) :
    ends p x y ∧ ∃ a, (a,z)∈p.tiles ∧ md a x+md x z=md a z := by
  obtain ⟨a,ha,dist⟩ := pre _ _ hit
  have next : md a x+md x z=md a z := by
    have t := triangle a x z
    have s := triangle a y x
    rw [symmet y x] at s
    omega
  refine ⟨⟨?_,?_⟩,a,ha,next⟩
  · by_cases e : x=z
    · subst x
      have := (well.target z).mp (List.mem_map.mpr ⟨_,ha,rfl⟩)
      exact (mem_cat.mp this).symm
    have ne : x≠a := by intro k; subst a; omega
    exact .inr (well.middle _ _ ha _ next ne e)
  by_cases e : y=a
  · subst y
    have := (well.source a).mp (List.mem_map.mpr ⟨_,ha,rfl⟩)
    exact (mem_cat.mp this).symm
  exact .inr (well.middle _ _ ha _ dist e (by intro k; subst y; rw [(zero z z).mpr rfl] at less; omega))

theorem straight.update (well : Well p) (pre : straight p s)
    (ok : Fresh (s.map Prod.fst)) (hit : (y,z)∈s)
    (step : md x y=1) (less : md x z+1=md y z) : straight p (move s x y) := by
  intro b c h
  obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp h
  change (if u=y then (x,v) else (u,v))=(b,c) at e
  split at e
  · rename_i eq
    subst u
    have t := uniq_token ok m hit
    subst v
    cases e
    exact (classify_step well pre hit step less).2
  cases e
  exact pre _ _ m

theorem clean_piece {l : List I} {f : I → List Cell} (ok : Fresh (pack f l))
    {i : I} (has : i∈l) : Fresh (f i) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [pack,clean_cat] at ok
    rcases List.mem_cons.mp has with e|k
    · subst i; exact ok.1
    exact ih ok.2.1 k

theorem vac_after {x y : Cell} (ne : md x y=1) (s : Stock) :
    Vacant (move s x y) y := by
  intro z h
  obtain ⟨⟨a,b⟩,_,e⟩ := List.mem_map.mp h
  change (if a=y then (x,b) else (a,b))=(y,z) at e
  split at e
  · cases e; rw [(zero x x).mpr rfl] at ne; contradiction
  rename_i n; cases e; exact n rfl

namespace Dock
variable {D : Dock I} {bank : I → Stock} {i : I} {w : Word} {e : Log I}
  [DecidableEq I]

def each (bank : I → Stock) (b : Bool) (e : Log I) :=
  ∀ i, ∃ t, Play b (bank i) (select i e) t ∧ Settled t

def proper (D : Dock I) (e : Log I) :=
  ∀ j x y, (j,x,y)∈e → ends (D.part j) x y

theorem tag (run : Play false s w t) (ok : Fresh (s.map Prod.fst))
    (eq : s=D.register bank) (stay : ∀ i, straight (D.part i) (bank i))
    (last : Settled t) :
    ∃ e : Log I, edges e=w ∧ D.proper e ∧ each bank false e := by
  induction run generalizing bank with
  | @nil s =>
    subst s
    exact ⟨[],rfl,fun _ _ _ h => False.elim (by cases h),fun i =>
      ⟨_,.nil,fun x z h => last x z (D.mem.mpr ⟨i,h⟩)⟩⟩
  | @cons s t x y w step tail ih =>
    subst s
    obtain ⟨unit,free,z,hit,lo⟩ := step
    obtain ⟨i,m⟩ := D.mem.mp hit
    have dec := lo.resolve_left (by decide)
    have a := (classify_step (D.well i) (stay i) m unit dec).1
    have next := fresh_after (vacant_off free) (y:=y) ok
    have after := D.together (x:=x) ok m
    have new : ∀ j, straight (D.part j) (advance bank i x y j) := by
      intro j
      by_cases same : i=j
      · subst j
        rw [advance,if_pos rfl]
        rw [register,map_pack] at ok
        exact straight.update (D.well i) (stay i) (clean_piece ok (D.all i)) m unit dec
      rw [advance,if_neg same]
      exact stay j
    obtain ⟨r,e,proper,watch⟩ := ih next after new last
    refine ⟨(i,x,y)::r,?_,?_,?_⟩
    · change (x,y)::edges r=_
      rw [e]
    · intro j u v h
      rcases List.mem_cons.mp h with k|h0
      · cases k; exact a
      exact proper _ _ _ h0
    intro j
    obtain ⟨l,moves,fin⟩ := watch j
    refine ⟨l,?_,fin⟩
    by_cases same : i=j
    · subst j
      rw [advance,if_pos rfl] at moves
      rw [select,if_pos rfl]
      exact .cons ⟨unit,fun z h => free z (D.mem.mpr ⟨i,h⟩),z,m,.inr dec⟩ moves
    rw [advance,if_neg same] at moves
    rw [select,if_neg same]
    exact moves

theorem fuse (D : Dock I) (log : each bank true e) (trail : Trail a (edges e) b)
    (ok : Fresh ((D.register bank).map Prod.fst)) (empty : Vacant (D.register bank) a) :
    ∃ t, Play true (D.register bank) (edges e) t ∧ Settled t := by
  induction e generalizing bank a with
  | nil =>
    refine ⟨_,.nil,?_⟩
    intro x z m
    obtain ⟨i,hit⟩ := D.mem.mp m
    obtain ⟨t,run,close⟩ := log i
    rw [select] at run
    cases run
    exact close _ _ hit
  | cons h r ih =>
    obtain ⟨i,x,y⟩ := h
    change Trail a ((x,y)::edges r) b at trail
    cases trail with
    | cons tail =>
      obtain ⟨t,v,close⟩ := log i
      rw [select,if_pos rfl] at v
      cases v with
      | cons step rest =>
        obtain ⟨unit,_,z,m,_⟩ := step
        have eq := D.together (x:=a) ok m
        have sub : each (advance bank i a y) true r := by
          intro j
          by_cases same : i=j
          · subst j; rw [advance,if_pos rfl]
            exact ⟨_,rest,close⟩
          obtain ⟨t',v',close'⟩ := log j
          rw [select,if_neg same] at v'
          rw [advance,if_neg same]
          exact ⟨_,v',close'⟩
        have next := fresh_after (vacant_off empty) (y:=y) ok
        have void := vac_after unit (D.register bank)
        rw [eq] at next void
        obtain ⟨v',run,done⟩ := ih sub tail next void
        rw [←eq] at run
        exact ⟨v',.cons ⟨unit,empty,z,D.mem.mpr ⟨_,m⟩,.inl rfl⟩ run,done⟩

end Dock
end MDJoin
#print axioms MDJoin.Dock.tag
#print axioms MDJoin.Dock.fuse

