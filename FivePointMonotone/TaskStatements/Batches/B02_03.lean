import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch03Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-03.json")

def batch03 : Prop := BatchSpec batch03Witnesses 123 3158

end FivePointMonotone.OrderCertificate
