-- SPDX-License-Identifier: MIT
import MDVReplay

/-! 各个端口词的显式局部访问。对应牌表由 MDVPiece 给出。 -/
namespace MDVisit
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

def earlyProgram (guard : Bool) : List (List Word) :=
  orders
    (trail (tapIn guard false) [(0,0),(0,1),callOut])
    (trail returnIn [(1,0),(0,0),tapOut guard false])
    (trail (tapIn guard true) [(1,if guard then 2 else 1),tapOut guard true])

def lateProgram : List (List Word) :=
  orders
    (trail (tapIn false true) [(1,1),(0,1),callOut])
    (trail returnIn [(1,0),(1,1),tapOut false true])
    (trail (tapIn false false) [(0,0),tapOut false false])

def escapeProgram : List (List Word) :=
  orders
    (trail (tapIn true true) [(1,2),(1,1),(0,1),callOut])
    (trail returnIn [(1,0),(1,1),(1,2),tapOut true true])
    (trail (tapIn true false) [(0,0),tapOut true false])

def clockProgram : List (List Word) :=
  [[trail (clockIn false) [(0,0),clockOut false],
    trail (clockIn true) [(0,0),clockOut true]]]

def crossProgram : List (List Word) :=
  [[trail (crossIn false) [(0,1),(1,1),(1,0),crossOut false],
    trail (crossIn true) [(0,0),(0,1),(1,1),crossOut true]],
   [trail (crossIn true) [(0,0),(1,0),(1,1),crossOut true],
    trail (crossIn false) [(0,1),(0,0),(1,0),crossOut false]]]

theorem early_ok : covered tap false (tapWords false) (earlyProgram false)=true := by decide
theorem late_ok : covered tap false (tapWords true) lateProgram=true := by decide
theorem backup_ok : covered backup false (backupWords false) (earlyProgram true)=true := by decide
theorem escape_ok : covered backup true (backupWords true) escapeProgram=true := by decide
theorem clock_ok : covered clock false [clockWord] clockProgram=true := by decide
theorem cross_ok : covered cross false crossWords crossProgram=true := by decide

#print axioms escape_ok
#print axioms cross_ok

end MDVisit
