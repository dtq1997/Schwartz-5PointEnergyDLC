import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch10Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-10.json")

def batch10 : Prop := BatchSpec batch10Witnesses 124 1002

end FivePointMonotone.OrderCertificate
