import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch07Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-07.json")

def batch07 : Prop := BatchSpec batch07Witnesses 123 2387

end FivePointMonotone.OrderCertificate
