/- SPDX-License-Identifier: MIT
   舍弃未跟踪块的身份。穷尽所有待停数字，只把仍未停的一个移到指定位置。-/
import OrientPark
open ClearRows OptimalSearch
namespace Parking
set_option maxHeartbeats 1800000
variable {T : Type} {n : Int} {s t u : Board T} {z w y : Pos}
variable {v v' h h' : Cost T} {a b : Nat}

variable {k q u : Int} {p : T → Int} {i : T} {xs : List T}

theorem shorten (hit : i ∈ xs) :
    ∃ rest : List T, rest.length+1=xs.length ∧ ∀ j, j∈xs → j≠i → j∈rest := by
  induction xs with
  | nil => simp at hit
  | cons x xs ih =>
    rcases List.mem_cons.mp hit with eq|tail
    · subst x; exact ⟨xs,rfl,fun _ h ne => (List.mem_cons.mp h).resolve_left ne⟩
    · obtain ⟨r,l,w⟩ := ih tail
      refine ⟨x::r,by simp [l],?_⟩
      intro j h ne
      rw [List.mem_cons] at h ⊢
      exact Or.imp_right (fun m => w _ m ne) h

theorem least (xs : List T) (good : T → Prop) (score : T → Nat)
    (witness : ∃ i, i∈xs ∧ good i) :
    ∃ i, good i ∧ ∀ j, j∈xs → good j → score i ≤ score j := by
  induction xs with
  | nil => simp at witness
  | cons a rest ih =>
    by_cases yes : ∃ i, i∈rest ∧ good i
    · obtain ⟨i,g,best⟩ := ih yes
      by_cases better : good a ∧ score a < score i
      · refine ⟨a,better.1,?_⟩
        intro j h gj
        rcases List.mem_cons.mp h with eq|elsewhere
        · subst j; exact Nat.le_refl _
        · have := best j elsewhere gj; omega
      · refine ⟨i,g,?_⟩
        intro j h gj
        rcases List.mem_cons.mp h with eq|elsewhere
        · subst j; exact Nat.le_of_not_gt (fun e => better ⟨gj,e⟩)
        · exact best j elsewhere gj
    · obtain ⟨i,mem,g⟩ := witness
      have eq : i=a := (List.mem_cons.mp mem).resolve_right (fun h => yes ⟨i,h,g⟩)
      subst i
      refine ⟨a,g,?_⟩
      intro j h gj
      have eq' : j=a := (List.mem_cons.mp h).resolve_right (fun hh => yes ⟨j,hh,gj⟩)
      rw [eq']; exact Nat.le_refl _

structure Spots (n q : Int) (p : T → Int) : Prop where
  inside : ∀ i, 1<p i ∧ p i<n ∧ p i≠q
  apart : ∀ i j, j≠i → p j+2≤p i ∨ p i+2≤p j

structure Ready (k q : Int) (s : Board T) (p : T → Int) (xs : List T) : Prop where
  lane : ∀ j, (s j).2≠q
  done : ∀ j, (s j).1=k → (s j).2=p j
  rest : ∀ j, (s j).1≠k → 3 ≤ ((s j).1-k).natAbs ∧ j∈xs

theorem frontier (ok : Proper n s (u,q)) (spot : Spots n q p)
    (rd : Ready k q s p xs) (active : ∃ i, (s i).1≠k) :
    ∃ i side, (s i).1≠k ∧ i∈xs ∧ Front n k q s i (p i) side := by
  obtain ⟨j,d⟩ := active
  obtain ⟨a,ga,ba⟩ := least xs (fun i => (s i).1≠k) (fun i => ((s i).1-k).natAbs)
    ⟨j,(rd.rest j d).2,d⟩
  obtain ⟨i,gi,bi⟩ := least xs (fun i => (s i).1=(s a).1) (fun i => ((s i).2-q).natAbs)
    ⟨a,(rd.rest a ga).2,rfl⟩
  have ne : (s i).1≠k := by rw [gi]; exact ga
  let side := if (s i).2<q then (s i).2+1 else (s i).2-1
  refine ⟨i,side,ne,(rd.rest i ne).2,spot.inside _,(rd.rest i ne).1,rd.lane,?_,?_,?_,?_⟩
  · have pq := ok.blank; have sq := ok.labeled i; have nz := rd.lane i
    unfold InBoard at pq sq; dsimp at pq
    dsimp [side]; split <;> omega
  · intro j ej
    have row := congrArg Prod.fst ej; dsimp only at row
    have col : (s j).2=side := congrArg Prod.snd ej
    have nj : (s j).1≠k := by rw [row]; exact ne
    have b := bi j (rd.rest j nj).2 (row.trans gi)
    have nz := rd.lane i
    rw [col] at b
    dsimp [side] at b; split at b <;> omega
  · intro j
    by_cases eq : (s j).1=k
    · exact Or.inl eq
    · rw [gi]; exact Or.inr (ba j (rd.rest j eq).2 eq)
  · intro j eq
    have diff : j≠i := by intro e; subst j; exact ne eq
    rw [rd.done j eq]; exact spot.apart _ _ diff

#print axioms frontier

def toV (s : Board T) (k : Int) : Cost T := fun i => ((s i).1-k).natAbs
def toH (s : Board T) (p : T → Int) : Cost T := fun i => ((s i).2-p i).natAbs
def garage (k : Int) (p : T → Int) : Board T := fun i => (k,p i)

variable [DecidableEq T]

theorem many (ok : Proper n s (u,q)) (spot : Spots n q p)
    (rd : Ready k q s p xs) (center : 1≤k ∧ k≤n)
    (d : Nat) (enough : xs.length ≤ d) :
    ∃ m : Nat, (m:Int) ≤ 15*n*(d:Int) ∧
      Path n s (u,q) (garage k p) (u,q) (toV s k) (toH s p) m := by
  induction d generalizing s xs
  all_goals
    by_cases active : ∃ i, (s i).1≠k
    case neg =>
      have same : s=garage k p := by
        funext j
        have eq : (s j).1=k := by exact Decidable.byContradiction fun e => active ⟨j,e⟩
        exact Prod.ext eq (rd.done _ eq)
      subst s
      have hv : toV (garage k p) k = zero := by funext _; simp [toV,garage,zero]
      have hh : toH (garage k p) p = zero := by funext i; simp [toH,garage,zero]
      rw [hv,hh]
      exact ⟨0,Int.mul_nonneg (by omega) (by omega),.stay _ _⟩
    case' pos =>
      obtain ⟨i,side,_,mem,fr⟩ := frontier ok spot rd active
      obtain ⟨rst,eq,part⟩ := shorten mem
      try omega
  · rename_i d ih _
    obtain ⟨first,le,run⟩ := park_one ok fr center
    have rd' : Ready k q (put s i (k,p i)) p rst := by
      constructor
      · intro j
        by_cases e : j=i
        · subst j; simp; exact (spot.inside i).2.2
        · rw [put_other _ _ e]; exact rd.lane _
      · intro j
        by_cases e : j=i
        · subst j; simp
        · rw [put_other _ _ e]; exact rd.done _
      · intro j
        by_cases e : j=i
        · subst j; simp
        · rw [put_other _ _ e]
          intro ne
          exact ⟨(rd.rest _ ne).1,part _ (rd.rest _ ne).2 e⟩
    obtain ⟨rest,le',tail⟩ := ih (preserve run ok) rd' (by omega)
    have all := run.join tail
    have ev : plus (billOne i ((s i).1-k).natAbs) (toV (put s i (k,p i)) k) = toV s k := by
      funext j; by_cases e : j=i <;> simp [plus,billOne,toV,put,e]
    have eh : plus (billOne i ((s i).2-p i).natAbs) (toH (put s i (k,p i)) p) = toH s p := by
      funext j; by_cases e : j=i <;> simp [plus,billOne,toH,put,e]
    rw [ev,eh] at all
    refine ⟨_,?_,all⟩
    rw [Int.ofNat_succ d,Int.mul_add,Int.mul_one]
    omega

#print axioms many
end Parking
