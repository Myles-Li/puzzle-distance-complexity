-- SPDX-License-Identifier: MIT
-- 对接实际最短方向串的双射接口。
import MDFParsimoniousNet
import MDBMatch
namespace MDFlow.Parsimonious
open Priority
variable {I J : Type} [DecidableEq I] [DecidableEq J] (F : Triple I J)
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1600000

theorem law :
    MDBudget.Match.Law (Priority.net F.schema) (Bip.Source.Satisfies F)
      (encode F) (decode F) (play F) :=
  ⟨fun _ h => forward F h,fun _ _ h g => backward F h g⟩

#print axioms law
end MDFlow.Parsimonious
