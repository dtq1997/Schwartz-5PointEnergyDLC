import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch11Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-11.json")

def batch11 : Prop := BatchSpec batch11Witnesses 124 360

end FivePointMonotone.OrderCertificate
