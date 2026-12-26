-- SPDX-License-Identifier: MIT
-- 单边和单变量公式的实际编译、费用及逐位回答解码。
import MDFOracleTape
import MDFSmallCount
namespace MDBudget.Answer.Examples
open MDFlow.Bip MDFlow.Bip.Small MDFlow.Bip.Source
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

theorem unit_words : oracle unitClause=262665 := by
  rw [oracle,MDCalls.BIS.counted,weighted]

theorem unit_decode :
    Binary.value (Answer.decode (FromTriple.encode unitClause) (Binary.bits 21 262665)).val=1 := by
  have h : Binary.value (Binary.bits 21 262665)=oracle unitClause := by
    rw [unit_words,Binary.bits_value _ _ (by decide)]
  exact (decode_ok unitClause _ h).1.trans Small.bits

def edgeBill :=
  let z := Bipartite.build (Bipartite.encode edge)
  (z.val.taps.length,z.val.clocks.length,z.val.wire.length,z.val.trace.length,z.time,Bipartite.cap 3 1)

def unitBill :=
  let z := FromTriple.build (FromTriple.encode unitClause)
  (z.val.taps.length,z.val.clocks.length,z.val.wire.length,z.val.trace.length,z.time,FromTriple.cap 1 1)

def answerBill :=
  let z := Answer.decode (FromTriple.encode unitClause) (Binary.bits 21 262665)
  (z.val,Binary.value z.val,z.time,Answer.cap 1)

#eval edgeBill
#eval unitBill
#eval answerBill
#print axioms unit_decode
end MDBudget.Answer.Examples
