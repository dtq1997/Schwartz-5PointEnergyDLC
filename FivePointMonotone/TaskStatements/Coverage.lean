import FivePointMonotone.TaskStatements.Batches.B02_01
import FivePointMonotone.TaskStatements.Batches.B02_02
import FivePointMonotone.TaskStatements.Batches.B02_03
import FivePointMonotone.TaskStatements.Batches.B02_04
import FivePointMonotone.TaskStatements.Batches.B02_05
import FivePointMonotone.TaskStatements.Batches.B02_06
import FivePointMonotone.TaskStatements.Batches.B02_07
import FivePointMonotone.TaskStatements.Batches.B02_08
import FivePointMonotone.TaskStatements.Batches.B02_09
import FivePointMonotone.TaskStatements.Batches.B02_10
import FivePointMonotone.TaskStatements.Batches.B02_11
import FivePointMonotone.TaskStatements.Batches.B02_12
import FivePointMonotone.TaskStatements.Batches.B02_13
import FivePointMonotone.TaskStatements.Batches.B02_14

namespace FivePointMonotone.OrderCertificate

/-- B02. Each fixed batch is accepted by the same integer checker. -/
structure AllBatchesAccepted : Prop where
  accepted01 : batch01
  accepted02 : batch02
  accepted03 : batch03
  accepted04 : batch04
  accepted05 : batch05
  accepted06 : batch06
  accepted07 : batch07
  accepted08 : batch08
  accepted09 : batch09
  accepted10 : batch10
  accepted11 : batch11
  accepted12 : batch12
  accepted13 : batch13
  accepted14 : batch14

noncomputable def batchParts : List (Array Witness) :=
  [batch01Witnesses, batch02Witnesses, batch03Witnesses, batch04Witnesses, batch05Witnesses, batch06Witnesses, batch07Witnesses, batch08Witnesses, batch09Witnesses, batch10Witnesses, batch11Witnesses, batch12Witnesses, batch13Witnesses, batch14Witnesses]

def CoverageComplete : Prop := CoverageSpec batchParts

/-- The original residual, with a strictly positive coordinate active for each claim. -/
def PositiveResidual (w : Witness) : Prop :=
  let s := buildSystem w.model
  ∃ r, replayResidual s.axes.size s.eqs s.ineqs w.multipliers = some r ∧
    (∀ z ∈ r.toList, 0 ≤ z) ∧
    ∀ p ∈ w.claims.toList, ∃ i < s.axes.size,
      0 < r[i]! ∧ axisActive (oriented p) (s.axes[i]!) = true

def ThreeFactorResiduals : Prop :=
  ∀ ws ∈ batchParts, ∀ w ∈ ws.toList, w.model.three = true → PositiveResidual w

end FivePointMonotone.OrderCertificate
