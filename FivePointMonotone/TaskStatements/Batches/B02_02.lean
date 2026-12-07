import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch02Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-02.json")

def batch02 : Prop := BatchSpec batch02Witnesses 123 518

end FivePointMonotone.OrderCertificate
