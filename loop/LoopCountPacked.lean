-- 从无向 Hamilton 端点计数到真实字计数的自描述位流。可选输入一条已知的源路径。
import LoopBoundCount
import LoopCommonPack
namespace LoopLock.Counting
open LoopLock.Compare LoopLock.Sharp
open LoopLock.SAT (unpack)

def boardSize (vs : List Int) := 12*(vs.length+2)+1
def budget (vs : List Int) := 10*(vs.length+2)+2
def area (vs : List Int) : Int := (boardSize vs : Int)
def compiledBoard (vs : List Int) (es : List Slot) (a b p q : Int) :=
  graphBoard (area vs) (p::q::vs) (aug es a b p q) 4

def supplied (vs : List Int) (es : List Slot) (a b p q : Int) (xs : List Int) :=
  undo (graphWord (area vs) (p::q::vs) (aug es a b p q) 4 (pin p q xs))

def bundleBits (vs : List Int) (es : List Slot) (a b p q : Int) (w : Word) :=
  encode (area vs) (budget vs) w (compiledBoard vs es a b p q)

def factor (vs : List Int) := 2*multiplier (vs.length+2) 4 1

variable {vs xs : List Int} {es : List Slot} {p q a b : Int} {m : Nat} {w : Word}

theorem area_large (p q : Int) (vs : List Int) : side (p::q::vs) 4 ≤ area vs := by
  simp [area,boardSize,side]; omega

theorem budget_fit (vs : List Int) : budget vs ≤ (area vs).toNat := by
  rw [area,Int.toNat_ofNat]
  unfold budget boardSize
  omega

theorem board_valid (d : Ends vs es a b p q) :
    BoardPerm (area vs) (compiledBoard vs es a b p q) :=
  graph_perm d.board (area_large _ _ _)

theorem bundle_size (short : w.length≤(area vs).toNat) :
    (bundleBits vs es a b p q w).length ≤ bitSize (boardSize vs) :=
  encode_size (by rw [area,Int.toNat_ofNat]; exact Nat.le_refl _) short

theorem bundle_read (short : w.length≤(area vs).toNat) (l : Legal (area vs) w) :
    unpack (bundleBits vs es a b p q w)=⟨area vs,(budget vs:Int),w,
      readBoard (area vs) (writeBoard (area vs) (compiledBoard vs es a b p q))⟩ :=
  unpack_encode (Int.ofNat_nonneg _) (budget_fit _) short l

theorem packed_count (d : Ends vs es a b p q) (t : Counts (Between vs es a b) m) :
    let data := bundleBits vs es a b p q []
    let z := unpack data
    data.length ≤ bitSize (boardSize vs) ∧ Reachable z.n z.position ∧
    Counts (Short z.n z.position z.threshold) (m*factor vs) := by
  have u : ([] : Word).length ≤ (area vs).toNat := Nat.zero_le _
  refine ⟨bundle_size u,?_,?_⟩
  · exact unpack_reachable (Int.ofNat_nonneg _) (budget_fit _) u (nilLegal _)
      (board_valid d) (graph_reachable d.board (area_large _ _ _))
  · have h := between_count d t (area_large p q vs)
    rw [bundle_read u (nilLegal _)]
    have e : 10*((vs.length:Int)+2)+2=(budget vs:Int) := by simp [budget]
    rw [e,←Nat.mul_two,Nat.mul_assoc] at h
    exact h.replace (fun v => by simp only [Short,read_solve (board_valid d)]; exact Iff.rfl)

theorem supplied_spec (d : Ends vs es a b p q) (s : Between vs es a b xs) :
    let u := supplied vs es a b p q xs
    Optimal (area vs) (compiledBoard vs es a b p q) u ∧ u.length=budget vs := by
  have t := (pinned_iff d).mpr s
  have k := (graph_solve d.board (area_large _ _ _) t.1).2.2
  rw [(pieces_one _ _).mpr t.2] at k
  refine ⟨between_solution d s (area_large _ _ _),?_⟩
  simp only [supplied,budget]
  simp only [charge,List.length_cons] at k
  omega

theorem packed_known (d : Ends vs es a b p q) (s : Between vs es a b xs)
    (t : Counts (Between vs es a b) m) :
    let data := bundleBits vs es a b p q (supplied vs es a b p q xs)
    let z := unpack data
    data.length ≤ bitSize (boardSize vs) ∧
    Optimal z.n z.position z.word ∧ (z.word.length:Int)=z.threshold ∧
    Counts (Optimal z.n z.position) (m*factor vs) ∧
    Counts (Short z.n z.position z.threshold) (m*factor vs) := by
  obtain ⟨opt,len⟩ := supplied_spec d s
  have short := Nat.le_trans (Nat.le_of_eq len) (budget_fit vs)
  have u := packed_count d t
  dsimp only at u ⊢
  rw [bundle_read (w:=[]) (vs:=vs) (Nat.zero_le _) (nilLegal _)] at u
  rw [bundle_read short opt.1]
  refine ⟨bundle_size short,(read_optimal (board_valid d) _).mpr opt,by simp [len],?_,u.2.2⟩
  have eq := threshold_of_hamilton d.board (area_large _ _ _) (by simp)
    ⟨_,(pinned_iff d).mpr s⟩
  rw [show charge (p::q::vs).length 4 1=(budget vs:Int) by simp [charge,budget]; omega] at eq
  apply u.2.2.replace
  intro v
  simp only [Short,read_optimal (board_valid d),read_solve (board_valid d)]
  exact (eq v).symm

#print axioms packed_count
#print axioms packed_known
end LoopLock.Counting
