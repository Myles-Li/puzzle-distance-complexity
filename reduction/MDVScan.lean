-- SPDX-License-Identifier: MIT
import MDVRender
import MDRoot
/-!
按空格的出发格确定单元号，从后向前合并同一次访问。
读回只扫描坐标和静态单元表，不给调用次序或模式作提示。
-/
namespace MDJoin
open MDVisit
namespace Tape
set_option maxHeartbeats 1200000

variable {I : Type} {D : Dock I} {cs e : Log I}
  {x y a b c : Cell} {u w : Word} {i : I}

def owner (D : Dock I) (x : Cell) : List I → Option I
  | [] => none
  | j::js => if x∈(D.part j).core++(D.part j).ins then some j else owner D x js

theorem owner_on (m : x∈(D.part i).core++(D.part i).ins) {l : List I} (has : i∈l) :
    owner D x l=some i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [owner]
    split
    · rename_i inD
      rw [D.dst j i x inD m]
    rename_i out
    rcases List.mem_cons.mp has with eq|k
    · subst j; contradiction
    exact ih k

def digest (D : Dock I) : Word → Log I
  | [] => []
  | (a,b)::w =>
    let tail := digest D w
    match owner D a D.ids with
    | none => tail
    | some i =>
      if b∈(D.part i).core then
        match tail with
        | [] => []
        | (_,_,c)::rest => (i,a,c)::rest
      else (i,a,b)::tail

theorem digest_one (v : Visit (D.part i) a w b)
    (atIn : a∈(D.part i).core++(D.part i).ins) (tail : Word) :
    digest D (w++tail)=(i,a,b)::digest D tail := by
  induction v with
  | stop _ off =>
    simp only [List.cons_append,digest,owner_on atIn (D.all _),if_neg off]; rfl
  | next m _ ih =>
    have h := ih (mem_cat.mpr (.inl m))
    change digest D (List.append _ tail)=_ at h
    simp only [List.cons_append,digest,owner_on atIn (D.all _),if_pos m,h]

theorem digest_ok (run : D.Splice a cs b e) : digest D (edges e)=cs := by
  induction run with
  | stop => rfl
  | part start visit _ ih =>
    rw [edges,List.map_append]
    change digest D (edges (paint _ _)++edges _) = _
    rw [edges_paint,digest_one visit (mem_cat.mpr (.inr start)),ih]

def innerWord (w : Word) := (((w.drop 1).reverse).drop 1).reverse

theorem inner_surround (w : Word) : innerWord (surround w)=w := by
  simp [innerWord,surround,List.reverse_append]

def readLog (D : Dock I) (w : Word) := digest D (innerWord w)

theorem readLog_ok (run : D.Splice a cs b e) : readLog D (surround (edges e))=cs := by
  rw [readLog,inner_surround,digest_ok run]

#print axioms readLog_ok


end Tape
end MDJoin
