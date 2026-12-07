import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch06Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-06.json")

def batch06 : Prop := BatchSpec batch06Witnesses 124 453

end FivePointMonotone.OrderCertificate
