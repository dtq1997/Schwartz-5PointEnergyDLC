import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch13Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-13.json")

def batch13 : Prop := BatchSpec batch13Witnesses 123 582

end FivePointMonotone.OrderCertificate
