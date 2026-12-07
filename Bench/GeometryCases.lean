import FivePointMonotone.Solutions.Orders.B02.PackedCases
import FivePointMonotone.Solutions.Orders.B02.Grid
import FivePointMonotone.Verification.TaskAudit

/- A fixed order in two different directories, a strengthened system, and
two cut replays. The latter range from 64 claims sharing a positive axis
to the largest ordinary fixed system by number of selected terms.
The source batch, witness and original checker stay the same. -/
namespace FivePointMonotone.Solutions.Orders.Batches
open OrderCertificate

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

geometric_case certfixedOrder from w04 batch04Data 51 bits 80 axes [94] claims 1 cuts []

theorem fixedOrder : PositiveResidual w04[51]! := certfixedOrder
def SpecfixedOrder : Prop := PositiveResidual w04[51]!
#audit_task fixedOrder : SpecfixedOrder
#print axioms fixedOrder

geometric_case certwithSlackRow from w03 batch03Data 86 bits 35 axes [90] claims 1 cuts []

theorem withSlackRow : PositiveResidual w03[86]! := certwithSlackRow
def SpecwithSlackRow : Prop := PositiveResidual w03[86]!
#audit_task withSlackRow : SpecwithSlackRow
#print axioms withSlackRow

geometric_case certfreeOrder from w01 batch01Data 6 bits 53 axes [150] claims 64 cuts [55, 115, 215]

theorem freeOrder : PositiveResidual w01[6]! := certfreeOrder
def SpecfreeOrder : Prop := PositiveResidual w01[6]!
#audit_task freeOrder : SpecfreeOrder
#print axioms freeOrder

geometric_case certlargestFixed from w09 batch09Data 8 bits 141 axes [110] claims 1 cuts [130, 214, 351, 443]

theorem largestFixed : PositiveResidual w09[8]! := certlargestFixed
def SpeclargestFixed : Prop := PositiveResidual w09[8]!
#audit_task largestFixed : SpeclargestFixed
#print axioms largestFixed

end FivePointMonotone.Solutions.Orders.Batches

namespace FivePointMonotone.Solutions.Orders.Batches.Grid
open Triple

def visit (b : ℕ) (x : Witness) :=
  let m := x.model
  let idx := find m.allowed
  let a := Planes.eqs m idx
  let c := Planes.ineqs m idx
  Packed.walk b (Planes.width m) a.size x.multipliers.toList 0 (a.toList ++ c.toList) Packed.start

theorem same (b : ℕ) (x : Witness) : Packed.visit b x = visit b x := by
  rw [Packed.visit_eq]
  unfold Packed.reference visit
  dsimp only
  rw [Planes.directory_eq,correct]
  rfl

set_option maxRecDepth 64000
set_option maxHeartbeats 96000000
set_option Elab.async false

theorem fixed : PositiveResidual w04[51]! := by
  refine Planes.positive (js := [94]) (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel)
  apply Packed.checked (b := 80) (by decide +kernel)
  rw [Packed.test,same]
  decide +kernel

def Test : Prop := PositiveResidual w04[51]!
#audit_task fixed : Test
#print axioms fixed

end FivePointMonotone.Solutions.Orders.Batches.Grid
