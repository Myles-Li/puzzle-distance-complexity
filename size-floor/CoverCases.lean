-- SPDX-License-Identifier: MIT
-- 下界计数的是必须覆盖的具体局面。允许任意选表和接入策略，不对压缩字节数或时间作断言。
import CoverBall
import CoverPack
import CoverReverse
import CoverTiles
import CoverGrid
import CoverShift
import CoverLoop
import TileBall
import ShiftBall
namespace Coverage

-- 只要求接到某个表项。允许重叠、重复、任选表项以及事先做任意计算。
theorem explicitBound {X : Type} {ok : X → Prop} {e : X → X → Prop}
    {d N r : Nat} {targets : List X} (many : Many ok N)
    (symm : Sym e) (deg : Degree e d)
    (hit : ∀ x, ok x → ∃ y, y ∈ targets ∧ ∃ k, k ≤ r ∧ Path e x y k) :
    N ≤ targets.length * cap d r :=
  pack many ((orient symm).mpr hit) (fun x => ball symm deg x r)

def tileHit (r : Nat) (targets : List (SlideCore.Board × SlideCore.Cell)) :=
  ∀ A a, SlideCore.Solvable 5 A a →
    ∃ y, y ∈ targets ∧ SlideCore.Run 5 A y.1 a y.2 r

def loopHit (r : Nat) (targets : List (Rect.Board 5 5)) :=
  ∀ x : Rect.Board 5 5, Rect.Reachable x →
    ∃ y, y ∈ targets ∧ Rect.Short r (y * x.rev)

-- 同一个结论对所有半径都成立。两个假设直接使用各自的真实移动关系。
theorem tilesBound {r : Nat} {targets : List (SlideCore.Board × SlideCore.Cell)}
    (hit : tileHit r targets) : count 25 ≤ targets.length * cap 4 r := by
  apply explicitBound tileMany tileSym tileDegree
  rintro ⟨A,a⟩ h
  obtain ⟨y,mem,walk⟩ := hit A a h
  exact ⟨y,mem,tilePath walk⟩

theorem loopsBound {r : Nat} {targets : List (Rect.Board 5 5)}
    (hit : loopHit r targets) : count 25 ≤ targets.length * cap 20 r := by
  apply explicitBound loopMany loopSym loopDegree
  intro x h
  obtain ⟨y,mem,k,le,steps⟩ := hit x h
  exact ⟨y,mem,k,le,loopPath.mpr steps⟩

-- 表中只有标准目标时，恰好是上帝之数的上界判定。
theorem oneTileTarget (K : Nat) :
    tileHit K [(id,SlideCore.corner 5)] ↔ SlideCore.Major 5 K := by
  simp [tileHit,SlideCore.Major]

theorem oneLoopTarget (K : Nat) :
    loopHit K [1] ↔ Rect.Bounds 5 5 K := by
  simp [loopHit,Rect.Bounds]
  exact ⟨fun h x g => by simpa using (h x g).rev,
    fun h x g => (h x g).rev⟩

-- 两个具体数都是把商向上取整。不是最小表大小已经达到该值的断言。
theorem tilesTwenty {targets : List (SlideCore.Board × SlideCore.Cell)}
    (hit : tileHit 20 targets) : 1112142898848772 ≤ targets.length := by
  have a := tilesBound hit
  rw [show count 25 = 7755605021665492992000000 by decide,
      show cap 4 20 = 6973568801 by decide] at a
  omega

theorem loopsTen {targets : List (Rect.Board 5 5)}
    (hit : loopHit 10 targets) : 1138471552256 ≤ targets.length := by
  have a := loopsBound hit
  rw [show count 25 = 7755605021665492992000000 by decide,
      show cap 20 10 = 6812295842001 by decide] at a
  omega

-- 把几何与交换规则得到的单个中心覆盖上限代入，强于统一度数给出的两个数。
theorem tiles20 {targets : List (SlideCore.Board × SlideCore.Cell)}
    (hit : tileHit 20 targets) : 70418441877266164 ≤ targets.length := by
  have c : Covers (fun x : SlideCore.Board × SlideCore.Cell =>
      SlideCore.Solvable 5 x.1 x.2) tileEdge targets 20 := by
    apply (orient tileSym).mpr
    rintro ⟨A,a⟩ s
    obtain ⟨y,mem,walk⟩ := hit A a s
    exact ⟨y,mem,tilePath walk⟩
  have b := packAt tileMany c tileBall
  rw [show count 25 = 7755605021665492992000000 by decide] at b
  omega

theorem loops10 {targets : List (Rect.Board 5 5)}
    (hit : loopHit 10 targets) : 13110813825076 ≤ targets.length := by
  have c : Covers Rect.Reachable loopEdge targets 10 := by
    apply (orient loopSym).mpr
    intro x s
    obtain ⟨y,mem,k,le,steps⟩ := hit x s
    exact ⟨y,mem,k,le,loopPath.mpr steps⟩
  have b := packAt loopMany c shiftBall
  rw [show count 25 = 7755605021665492992000000 by decide] at b
  omega

#print axioms tiles20
#print axioms loops10
#print axioms explicitBound
#print axioms tilesBound
#print axioms loopsBound
#print axioms oneTileTarget
#print axioms oneLoopTarget
#print axioms tilesTwenty
#print axioms loopsTen
end Coverage
