import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch09Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-09.json")

def batch09 : Prop := BatchSpec batch09Witnesses 124 2164

end FivePointMonotone.OrderCertificate
