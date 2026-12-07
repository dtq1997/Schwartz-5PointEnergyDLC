import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch08Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-08.json")

def batch08 : Prop := BatchSpec batch08Witnesses 124 1187

end FivePointMonotone.OrderCertificate
