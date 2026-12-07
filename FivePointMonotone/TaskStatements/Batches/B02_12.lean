import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch12Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-12.json")

def batch12 : Prop := BatchSpec batch12Witnesses 124 781

end FivePointMonotone.OrderCertificate
