import FivePointMonotone.Solutions.Orders.B01
import FivePointMonotone.Solutions.Orders.B02
import FivePointMonotone.Solutions.Orders.B06
import FivePointMonotone.Verification.TaskAudit

/- Combine the three registered proofs on the common input. -/
namespace FivePointMonotone.Solutions.Orders.Integration
open FivePointMonotone.OrderCertificate Batches

theorem coverage (h : Residuals) : CoverageComplete :=
  b06_conditional b01 (b02_iff.mpr h)

theorem three_coverage (h : ThreeFactorResiduals) : CoverageComplete :=
  b06_conditional b01 (b02_conditional h)

def Checked : Prop := AllBatchesAccepted ↔ Residuals
def Three : Prop := AllBatchesAccepted ↔ ThreeFactorResiduals
def Cover : Prop := Residuals → CoverageComplete
def ThreeCover : Prop := ThreeFactorResiduals → CoverageComplete
#audit_task b01 : EnumerationComplete
#audit_task b02_iff : Checked
#audit_task b02_three : Three
#audit_task coverage : Cover
#audit_task three_coverage : ThreeCover
#print axioms three_coverage

end FivePointMonotone.Solutions.Orders.Integration
