import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch14Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-14.json")

def batch14 : Prop := BatchSpec batch14Witnesses 124 966

end FivePointMonotone.OrderCertificate
