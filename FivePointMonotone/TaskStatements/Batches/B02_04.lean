import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch04Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-04.json")

def batch04 : Prop := BatchSpec batch04Witnesses 124 376

end FivePointMonotone.OrderCertificate
