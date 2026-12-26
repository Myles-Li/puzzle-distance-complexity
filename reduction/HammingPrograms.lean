-- SPDX-License-Identifier: MIT
import HammingTree

/-! 对数次自适应询问到一次距离的前处理公式。所有信号和输出位置都显式编号。
    真实回答串只用于正确性结论，不参与目标公式的产生。 -/
namespace PuzzleLogic
open SwitchCost Form Physical
variable {n k a b K h : Nat}

def npTree (p : Questions (Fin a) Empty n) : Plan (Bits a) Unit n :=
  asPlan (fun _ => Empty.elim) p

def npAccept (p : Questions (Fin a) Empty n) : Form (Fin (HistSize n a)) :=
  pathTest p (leftIdx (a*n)) (fun i j => rightIdx n (component a n i j))
    (fun _ => Empty.elim)

def fromPacked (n a : Nat) (x : Bits (HistSize n a)) : Claims (Bits a) n :=
  (proposed n a x,claimsOf n a x)

theorem npAccept_iff (p : Questions (Fin a) Empty n) (x : Bits (HistSize n a)) :
    sat (npAccept p) x ↔ positive (npTree p) (fromPacked n a x) := by
  have eq : (fun i j => x (rightIdx n (component a n i j)))=claimsOf n a x := by
    funext i j
    exact (component_read a n (tailPart n (a*n) x) i j).symm
  rw [sat,npAccept,pathTest_eval (V:=Unit) (sample:=fun _ => Empty.elim)
     (vals:=fun _ => ()) (tags:=fun _ j => Empty.elim j),eq]
  rfl

def npCosts (n a : Nat) (i : Fin (maxAnswer n)) : Form (Fin (HistSize n a)) :=
  answerTable (leftIdx (a*n)) (fun z => unary (maxAnswer n) (maxAnswer n-rank z) i)

def npNet (p : Questions (Fin a) Empty n) := priceForm (npAccept p) (npCosts n a)

theorem npNet_iff (p : Questions (Fin a) Empty n)
    (q : Bits (maxAnswer n)) (x : Bits (HistSize n a)) :
    Holds (npNet p) q x ↔
      price (maxAnswer n) (positive (npTree p)) reversedRank q (fromPacked n a x) := by
  rw [npNet,price_eval _ _ (fun z => reversedRank (fromPacked n a z))
    (by intro y _ i; rw [npCosts,table_eval]; rfl)]
  simp only [price,npAccept_iff]

def npChange (p : Questions (Fin a) Empty n) :
    Change (price (maxAnswer n) (positive (npTree p)) reversedRank) (Holds (npNet p)) where
  expand _ y := pack y.1 y.2
  project _ := fromPacked n a
  good q y h := by
    rw [npNet_iff]
    simpa only [fromPacked,unpackZ,unpackU] using h
  sound q x := (npNet_iff p q x).mp

abbrev NPSize (n k : Nat) := TreeSize n k+maxAnswer n*(TableSize n+3)+2

theorem npNet_size (p : Questions (Fin a) Empty n) (t : TreeBound k p) :
    (npNet p).size≤NPSize n k := by
  have e := pathTest_size p (leftIdx (a*n))
    (fun i j => rightIdx n (component a n i j)) (fun _ => Empty.elim) t
  change (npAccept p).size+k+8≤TreeSize n k at e
  have u := price_size (npAccept p) (npCosts n a) (fun _ => table_size _ _)
  unfold NPSize npNet
  omega

def sigmaTree (p : Questions (Fin a) (Fin b) n) : Plan (Bits a) (Bits b) n :=
  asPlan id p

abbrev Ch (n b : Nat) := Fin n × Fin b
def sigmaCheck (p : Questions (Fin a) (Fin b) n) : Statement (HistSize n a) (Ch n b) :=
  pathTest p (fun i => .inl (leftIdx (a*n) i))
    (fun i j => .inl (rightIdx n (component a n i j))) (fun i j => .inr (i,j))

def challenge (v : Ch n b → Bool) : Fin n → Bits b := fun i j => v (i,j)

theorem sigmaCheck_eval (p : Questions (Fin a) (Fin b) n)
    (x : Bits (HistSize n a)) (v : Ch n b → Bool) :
    eval (labels x v) (sigmaCheck p)=
      verifyPlan (sigmaTree p) (proposed n a x) (claimsOf n a x) (challenge v) := by
  have eq : (fun i j => labels x v (.inl (rightIdx n (component a n i j))))=claimsOf n a x := by
    funext i j
    exact (component_read a n (tailPart n (a*n) x) i j).symm
  have h := pathTest_eval (L:=Sum (Fin (HistSize n a)) (Ch n b)) (@id (Bits b)) p
    (fun i => .inl (leftIdx (a*n) i)) (fun i j => .inl (rightIdx n (component a n i j)))
    (fun i j => .inr (i,j)) (labels x v) (challenge v) (fun _ _ => rfl)
  rw [eq] at h
  exact h

def sigmaBit (p : Questions (Fin a) (Fin b) n) (i : Fin (maxAnswer n)) :
    Statement (HistSize n a) (Ch n b) :=
  yes (sigmaCheck p) (answerTable (fun j => .inl (leftIdx (a*n) j))
    (fun z => unary (maxAnswer n) (rank z) i))

def sigmaReward (p : Questions (Fin a) (Fin b) n) (x : Bits (HistSize n a))
    (v : Ch n b → Bool) := reward (sigmaTree p) x (challenge v)

theorem sigmaBit_eval (p : Questions (Fin a) (Fin b) n) (i : Fin (maxAnswer n))
    (x : Bits (HistSize n a)) (v : Ch n b → Bool) :
    eval (labels x v) (sigmaBit p i)=unary (maxAnswer n) (sigmaReward p x v) i := by
  rw [sigmaBit,eval_yes,sigmaCheck_eval,table_eval,sigmaReward,reward]
  cases verifyPlan (sigmaTree p) (proposed n a x) (claimsOf n a x) (challenge v)
  · simp [unary,Nat.not_lt_zero]
  rfl

def sigmaGraph (p : Questions (Fin a) (Fin b) n) :
    CostGraph (HistSize n a) (maxAnswer n) (Ch n b) :=
  graphForm (.lit true) (sigmaBit p)

theorem sigmaGraph_eval (p : Questions (Fin a) (Fin b) n) :
    Represents (sigmaGraph p) free (sigmaReward p) := by
  have h := graph_eval (.lit true) (sigmaBit p) (sigmaReward p)
    (fun x v _ i => sigmaBit_eval p i x v)
  intro x z y
  exact (h x z y).trans (by simp [Holds,free])

def sigmaExpand (p : Questions (Fin a) (Fin b) n) :
    Change (matrix (maxAnswer n) free (reward (sigmaTree p)))
      (matrix (maxAnswer n) free (sigmaReward p)) where
  expand _ y ij := y ij.1 ij.2
  project _ := challenge
  good _ _ h := h
  sound _ _ h := h

def sigmaNet (p : Questions (Fin a) (Fin b) n) :=
  matrixNet ((Indexing.fin n).prod (Indexing.fin b)) (sigmaGraph p)

def sigmaChange (p : Questions (Fin a) (Fin b) n) :
    Change (matrix (maxAnswer n) free (reward (sigmaTree p))) (Holds (sigmaNet p)) :=
  (sigmaExpand p).comp (netChange _ (sigmaGraph_eval p))

theorem sigmaBit_size (p : Questions (Fin a) (Fin b) n) (t : TreeBound k p)
    (i : Fin (maxAnswer n)) :
    (sigmaBit p i).size≤TreeSize n k+TableSize n+1 := by
  have e := pathTest_size (L:=Sum (Fin (HistSize n a)) (Ch n b)) p
    (fun i => .inl (leftIdx (a*n) i))
    (fun i j => .inl (rightIdx n (component a n i j))) (fun i j => .inr (i,j)) t
  change (sigmaCheck p).size+k+8≤TreeSize n k at e
  exact Nat.add_le_add_right (Nat.add_le_add (show (sigmaCheck p).size≤TreeSize n k by omega)
    (table_size _ _)) _

abbrev SigmaSize (n a k : Nat) :=
  1+maxAnswer n*(TreeSize n k+TableSize n+1+3)+2+MatrixOverhead (HistSize n a) (maxAnswer n)

theorem sigmaNet_size (p : Questions (Fin a) (Fin b) n) (t : TreeBound k p) :
    (sigmaNet p).size≤SigmaSize n a k :=
  Nat.le_trans (matrixNet_size _ _)
    (Nat.add_le_add_right (graph_size (.lit true) (sigmaBit p) (sigmaBit_size p t)) _)

-- 两个端到端读回命题都只调用一次数值结果。输出处理可以再应用任意给定函数。
theorem npRead (p : Questions (Fin a) Empty n) {β : Pos h}
    {d : Bits (maxAnswer n) → Board h} (e : Embed (physical β) (Holds (npNet p)) K d)
    {v : Nat} (out : Exact (ordinary β) (d (zeros (maxAnswer n))) v) :
    readMin n K v=honest (npTree p) := by
  obtain ⟨x,y,_⟩ := (transcriptMin (npTree p) (zeros a)).1
  have good := priceFeasible (maxAnswer n) reversedRank (H:=positive (npTree p)) ⟨x,y⟩
  exact singleMetric (npTree p) (zeros a) ((e.change (npChange p)).ordinary good) out

theorem sigmaRead (p : Questions (Fin a) (Fin b) n) {β : Pos h}
    {d : Bits (InputSize (HistSize n a) (maxAnswer n)) → Board h}
    (e : Embed (physical β) (Holds (sigmaNet p)) K d) (g : Gates d)
    {v : Nat} (out : Worst (ordinary β) (candidates d (zeros (maxAnswer n))) v) :
    readMax n K v=honest (sigmaTree p) := by
  have good := matrix_feasible (maxAnswer n) (reward (sigmaTree p)) (H:=free)
    (fun _ => ⟨fun _ => zeros b,trivial⟩)
  have u := e.change (sigmaChange p)
  exact worstMetric (sigmaTree p) (zeros b) (u.ordinary good)
    (physicalCube u good g (zeros (maxAnswer n))) out

#print axioms npChange
#print axioms npNet_size
#print axioms sigmaChange
#print axioms sigmaNet_size
#print axioms npRead
#print axioms sigmaRead
end PuzzleLogic
