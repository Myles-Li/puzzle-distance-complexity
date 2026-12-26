-- SPDX-License-Identifier: MIT
import MDVUnique
/-!
保底门十步的全部端口词。严格模式零可以插入一次两步往返。
模式一的十步实现则仍然唯一。此处枚举所有放宽步，唯一剪枝为剩余距离。
-/
namespace MDVisit
set_option maxHeartbeats 9000000
set_option maxRecDepth 6000
namespace Guard
variable {s t : Stock} {x y z : Cell} {w cs rev : Word} {parts : List Word}
  {q : Option Cell}

def detour : List (List Word) :=
  orders
    (trail (tapIn true false) [(0,0),(0,1),(0,0),(0,1),callOut])
    (trail returnIn [(1,0),(0,0),tapOut true false])
    (trail (tapIn true true) [(1,2),tapOut true true])

def ten (cs : Word) : List Word := lookup backup cs (detour ++ escapeProgram)
def permitted : List Word := backupWords false ++ backupWords true

def test (w : Word) :=
  let cs := read backup none w
  decide (cs∈permitted ∧ (cs∈backupWords true → chunks backup w=ten cs))

def explore : Nat → Stock → Option Cell → Word → Bool
  | 0,s,q,rev =>
    if q=none ∧ settledB s=true then test rev.reverse else true
  | n+1,s,q,rev =>
    if amount s≤n+1 then
      (entries backup q).all fun x =>
        s.all fun t =>
          if md x t.1=1 ∧ (t.1∈backup.core ∨ t.1∈backup.outs) ∧
              stepCheck true s x t.1=true then
            explore n (move s x t.1) (after backup t.1) ((x,t.1)::rev)
          else true
    else true

theorem ten_check : explore 10 backup.tiles none []=true := by decide

end Guard
end MDVisit
