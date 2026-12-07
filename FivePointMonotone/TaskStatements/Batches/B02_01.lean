import FivePointMonotone.TaskStatements.Orders

namespace FivePointMonotone.OrderCertificate

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16384 in
noncomputable def batch01Witnesses : Array Witness :=
  orderBatchData% (include_str "../../../Tasks/B02-01.json")

def batch01 : Prop := BatchSpec batch01Witnesses 123 1191

end FivePointMonotone.OrderCertificate
